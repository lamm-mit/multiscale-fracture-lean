#!/bin/bash
# subint.sh tag label c1 c2 xs NA npass cp cm HI LO : the four generated files of a phase sub-interval [pi - c1, pi - c2]
set -e
tag=$1; lab=$2; c1=$3; c2=$4; xs=$5; NA=$6; np=$7; cp=$8; cm=$9; HI=${10}; LO=${11}
python3 gen_endr.py $tag $lab $c1 $c2 $cp $cm 16 $HI $LO
python3 provedboxr.py $tag $lab pbox$tag$lab.json
python3 gen_rootpass.py RootPass$tag$lab pbox$tag$lab.json $np | tail -3
python3 gen_rootdata.py $tag $lab $c1 $c2
python3 gen_slope.py $tag $lab $c1 $c2 $cp $cm $xs $NA
