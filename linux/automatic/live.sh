#!/bin/sh
set -eu
source_dir=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cd "$1"
cc -O2 -Wall -Wextra "$source_dir/observe.c" -o obs
for r in 1 2 3;do
 case $r in
 1) design="10 59 2 9";;
 2) design="9 2 59 10";;
 3) design="59 9 10 2";;
 esac
 for n in $design; do
   echo "$r $n"
   ./obs $n 14 > "trial-$n-$r.csv"
 done
done
for n in 10 9 2 55; do
    ./obs "$n" 62 > "long-$n.csv"
done
