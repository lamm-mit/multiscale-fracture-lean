#!/bin/bash
# piece2.sh tag : second stage of a speed piece (after piece1.sh): a-priori bound, root files, profile ahead of
# the tip, straddling bonds, plan of the phase sub-ranges, their generated files, assembly.
set -e -o pipefail
tag=$1
python3 gen_A.py $tag | tail -1
python3 gen_dev.py $tag 1/20 > /dev/null
python3 gen_strad.py $tag 4 | tail -1
python3 plan_piece.py $tag | tail -1
python3 - $tag <<'PY'
import json, subprocess, sys, os
tag = sys.argv[1]
for s in json.load(open(f"plan{tag}.json")):
    a = f"{tag} {s['label']} {s['c1']} {s['c2']}"; b = f"{s['cp']} {s['cm']} {s['HI']} {s['LO']}"
    env = dict(os.environ); env.pop("SHARP", None)
    if s["kind"] == "X": cmd = f"./exclint.sh {a} {s['np']} {b}"
    elif s["kind"] == "K": cmd = f"./cutint.sh {a} {s['np']} {b}"
    else: cmd = f"./subint.sh {a} {s['xs']} 24 {s['np']} {b}"
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True, env=env)
    assert r.returncode == 0, (cmd, r.stdout[-500:], r.stderr[-800:])
print("sub-range files written")
PY
python3 gen_crack.py $tag
rm -f end${tag}ZZ.json pbox${tag}ZZ.json RootPass${tag}ZZ.json /root/work/LatticeFracture/LatticeFracture/Analytic/*${tag}ZZ.lean
