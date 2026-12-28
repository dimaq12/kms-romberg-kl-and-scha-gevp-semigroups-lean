"""Inventory of the public declarations of the Lean library, in source order.

Usage: python3 scripts/declaration_inventory.py [--write]
With --write, regenerates the root import file and AxiomAudit.lean.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "KmsRombergSchaGevp"
NEW_MODULES = [
    "SchaCoercivityUniquenessAndBrillouinDecoupling",
    "DoobKmsToeplitzAndSymmetryProjectiveDecay",
    "ModeLockedRombergCouplingAndCumulantDichotomy",
    "HylleraasUndheimGevpAndDeperturbedGvpt2",
]
MODULES = NEW_MODULES

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(private|protected)\s+)?(?:noncomputable\s+)?"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([^\s:({\[]+)"
)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def declarations(module):
    text = strip_comments((ROOT / LIB / (module.replace(".", "/") + ".lean")).read_text())
    stack = []
    out = []
    fields_of = None  # the structure whose fields are being read
    for line in text.splitlines():
        s = line.strip()
        if fields_of is not None:
            m = re.match(r"^  ([^\s:()]+)\s*:", line)
            if m:
                out.append(f"{fields_of}.{m.group(1)}")
                continue
            if line and not line.startswith(" "):
                fields_of = None
        m = re.match(r"^namespace\s+(\S+)", s)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        m = re.match(r"^section(?:\s+(\S+))?", s)
        if m:
            stack.append(("sec", m.group(1) or ""))
            continue
        m = re.match(r"^end(?:\s+(\S+))?\s*$", s)
        if m and stack:
            stack.pop()
            continue
        m = DECL.match(line)
        # anonymous instances do not match DECL; named instances are public declarations
        if m and m.group(1) != "private":
            name = m.group(3)
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                ns = ".".join(n for k, n in stack if k == "ns")
                full = f"{ns}.{name}" if ns else name
            out.append(full)
            # the fields of a structure are projections, hence public declarations
            if m.group(2) == "structure" and s.endswith("where"):
                fields_of = full
    return out


def inventory():
    return {mod: declarations(mod) for mod in MODULES}


def main():
    inv = inventory()
    total = sum(len(v) for v in inv.values())
    if "--write" in sys.argv:
        (ROOT / f"{LIB}.lean").write_text(
            "".join(f"import {LIB}.{m}\n" for m in MODULES))
        lines = [f"import {LIB}\n"]
        for mod, names in inv.items():
            lines.append(f"\n-- {mod} ({len(names)} declarations)\n")
            lines.extend(f"#print axioms {n}\n" for n in names)
        (ROOT / "AxiomAudit.lean").write_text("".join(lines))
    if "--json" in sys.argv:
        print(json.dumps(inv, indent=1))
    else:
        for mod, names in inv.items():
            print(f"{mod}: {len(names)}")
        print(f"total: {total}")


if __name__ == "__main__":
    main()
