#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
compile() {
    g++ -O3 -std=c++20 -march=native -pthread "$1.cpp" -o "$1"
}

case ${1:-all} in
    cyclic|patterned|all) mode=${1:-all} ;;
    *) echo "usage: $0 [cyclic|patterned|all]" >&2; exit 2 ;;
esac
if [[ $mode != patterned ]]; then
    cp "$base"/cyclic/*.{cpp,py,sh,json} .
    compile enumerate
    mv enumerate enum
    compile replay
    for solver in ./enum ./replay; do
        "$solver" --control
        status=0
        "$solver" --self-test > diagnostic || status=$?
        test "$status" -eq 10
        grep '^VIOLATION:' diagnostic
    done
    bash batch.sh
    cmp all.json tables.json
    cmp inventory.txt "$base/cyclic/inventory.txt"
    python3 extension.py | grep -Fx '80 1415118'
    echo 'Both enumerators reproduced all 49 pair domains'
fi

if [[ $mode != cyclic ]]; then
    cp "$base"/patterned/src/*.cpp "$base"/patterned/data/{all69_parts.txt,blitz_partition.json} .
    compile all14_sym_strong
    ./all14_sym_strong
    gzip -dc "$base/patterned/data/sym_14strong_tables.txt.gz" | cmp - sym_14strong_tables.txt
    compile audit_strong7
    ./audit_strong7 | tee audit
    grep -F 'sum(skipped+tested)=772066 d6_sat=1261 d6_sols_raw_verified=1262 d7_tested=2289 d7_sat=0' audit
    cmp double_sol_6clique.json "$base/patterned/data/double_sol_6clique.json"
    compile sweep_all_strong7
    ./sweep_all_strong7 | tee sweep
    grep -Fx 'COMPATIBLE STRONG 7-CLIQUES WITH M_sym: 0' sweep
    compile sweep_10strong
    ./sweep_10strong | tee sextets
    grep -Fx 'Compatible 6-neighbor sets around center 14: 9 / 3003 (total 6-table solutions=9)' sextets
    grep -Fx 'Total (6-sol, cand-7th-starter) pairs tested globally: 486, GLOBAL 7-neighbor extensions found: 0' sextets
    echo 'Patterned starter replay passed'
fi
