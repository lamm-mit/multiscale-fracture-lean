#!/bin/bash
# cutint.sh tag label c1 c2 npass cp cm HI LO : generated files (E, RootPass, D, K) of a phase sub-interval
# [pi - c1, pi - c2] treated by the free-body cut (sharp constants)
set -e
tag=$1; lab=$2; c1=$3; c2=$4; np=$5; cp=$6; cm=$7; HI=$8; LO=$9
export SHARP=1
python3 gen_endr.py $tag $lab $c1 $c2 $cp $cm 16 $HI $LO > /dev/null
python3 provedboxr.py $tag $lab pbox$tag$lab.json > /dev/null
python3 gen_rootpass.py RootPass$tag$lab pbox$tag$lab.json $np | tail -1
python3 gen_rootdata.py $tag $lab $c1 $c2 > /dev/null
python3 gen_cut.py $tag $lab $c1 $c2 $cp $cm
