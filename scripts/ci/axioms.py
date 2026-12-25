#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""axioms.py OUTPUT AXIOMS_LEAN: OUTPUT is the output of `lean` on scripts/ci/Axioms.lean.  Fail unless every `#print axioms`
line of AXIOMS_LEAN has an answer whose axioms are among propext, Classical.choice, Quot.sound (sorryAx or anything else fails),
and no `error` appears."""
import re, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
required = [l.split()[2] for l in open(sys.argv[2], encoding="utf-8") if l.startswith("#print axioms")]
if re.search(r"\berror\b", text):
    print("FAIL: the Lean output contains an error"); sys.exit(1)
if "sorryAx" in text:
    print("FAIL: sorryAx appears"); sys.exit(1)
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", text, re.S):
    found[m.group(1)] = {a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    found[m.group(1)] = set()
def lookup(r):
    for k, v in found.items():
        if k == r or k.endswith("." + r) or r.endswith("." + k):
            return v
    return None
bad = False
for r in required:
    v = lookup(r)
    if v is None:
        print("FAIL: no axiom line for", r); bad = True
    elif not v <= ALLOWED:
        print("FAIL:", r, "uses", sorted(v - ALLOWED)); bad = True
    else:
        print("ok:", r, sorted(v))
print("%d theorems required, %d answers found" % (len(required), len(found)))
sys.exit(1 if bad else 0)
