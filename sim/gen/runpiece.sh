#!/bin/bash
# runpiece.sh tag : both stages for piece tag (w in [tag-5, tag+5]/10000)
set -e -o pipefail
t=$1; lo=$((t*2/10-1)); hi=$((t*2/10+1))
python3 gen_piece.py $t $lo/2000 $hi/2000 > /dev/null
xi=$(python3 -c "import json;e=json.load(open('piece$t.json'))['exact'];from fractions import Fraction as F;print(round(float(F(e['xl'])+F(e['xu']))/2*10000))")
om=$(python3 -c "print(round(1e8/$t))")
./piece1.sh $t $lo/2000 $hi/2000 $om $xi
./piece2.sh $t
