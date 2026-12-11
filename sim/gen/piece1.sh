#!/bin/bash
# piece1.sh tag wlo whi om0 xi0 [np] : first stage of a speed piece (primitive enclosures, reference values,
# coefficients at the four reference phases, Green weights, rests, the two trial ends and their signs).
# om0, xi0 are numerators over 10000 (reference frequency and wave number near the piece centre).
set -e -o pipefail
tag=$1; wlo=$2; whi=$3; om=$4; xi=$5; np=${6:-40}
python3 gen_piece.py $tag $wlo $whi > /dev/null
python3 gen_ref.py $tag $om $xi 5973 10256 > /dev/null
python3 gen_ref.py ${tag}M $om $xi 1584 8000 > /dev/null
python3 gen_coef.py $tag Above Ref$tag $om/10000 $xi/10000 p 5973/10000 > /dev/null
python3 gen_coef.py $tag Below Ref$tag $om/10000 $xi/10000 m 10256/10000 > /dev/null
python3 gen_coef.py $tag Mid Ref${tag}M $om/10000 $xi/10000 p 1584/10000 > /dev/null
python3 gen_coef.py $tag Low Ref${tag}M $om/10000 $xi/10000 m 8000/10000 > /dev/null
python3 gen_green.py $tag 2721/10000 > /dev/null
python3 gen_rest.py $tag Ref$tag $om/10000 > /dev/null
python3 gen_conv.py $tag > /dev/null
python3 gen_end.py $tag 5973/10000 > /dev/null
python3 gen_dev.py $tag 1/20 > /dev/null
python3 mk_below.py $tag
python3 provedbox.py $tag Above pbox${tag}Above.json
python3 provedbox.py $tag Below pbox${tag}Below.json
python3 gen_pass.py Pass${tag}Above pbox${tag}Above.json 1 $np | tail -1
python3 gen_pass.py Pass${tag}Below pbox${tag}Below.json -1 $np | tail -1
python3 gen_sign.py $tag Above 5973/10000 > /dev/null
python3 gen_sign.py $tag Below 641/625 > /dev/null
echo stage1 ok
