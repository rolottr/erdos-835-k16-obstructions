#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
expect_fault() {
    local reason=$1 status=0
    shift
    "$@" > "$work/fault" || status=$?
    cat "$work/fault"
    [[ $status == 10 ]] && grep -Fqx "VIOLATION: $reason" "$work/fault" || {
        echo "Wrong exit or diagnostic for $*" >&2
        exit 1
    }
}

cyclic=(python3 -O cyclic/verify_835_r1.py)
expect_fault 'negative or nonintegral triple count' "${cyclic[@]}" --self-test mass
expect_fault 'marked cube identity' "${cyclic[@]}" --self-test cube
expect_fault 'missing or repeated edge in partition' "${cyclic[@]}" --self-test partition
expect_fault 'table edge or orbit coverage' "${cyclic[@]}" --self-test table
expect_fault 'six tables intersect' "${cyclic[@]}" --self-test collision
expect_fault 'compatible set cannot be excluded' "${cyclic[@]}" --self-test exclusion
"${cyclic[@]}" --control
"${cyclic[@]}"
expect_fault 'ordered triple numerator' python3 -O cyclic/triple_replay.py --self-test
python3 -O cyclic/triple_replay.py --control
python3 -O cyclic/triple_replay.py --dense > "$work/dense"
python3 -O cyclic/triple_replay.py --expanded > "$work/expanded"
cmp "$work/dense" "$work/expanded"
test "$(wc -l < "$work/dense")" -eq 10
echo 'Both ordered triple enumerations agree'

g++ -std=c++20 -O3 cyclic/census.cpp -o "$work/census"
"$work/census" > "$work/classes.hex"
python3 -O cyclic/normalize.py "$work/classes.hex" > "$work/census.json"
cmp cyclic/census.json "$work/census.json"
(cd cyclic && python3 -O check_joins.py) > "$work/joins"
cmp cyclic/joins.txt "$work/joins"
python3 -O cyclic/extension_replay.py

pattern=(python3 -O patterned/verify_835.py)
expect_fault 'duplicate edge (1, 2) in partition at row 1' "${pattern[@]}" --self-test
"${pattern[@]}" --control
"${pattern[@]}" --emit-constants "$work/pattern.json"
cmp patterned/constants.json "$work/pattern.json"
cmp cyclic/partition.json patterned/data/blitz_partition.json
python3 -O compare.py
g++ -std=c++20 -O3 patterned/src/check_ge8_strong.cpp -o "$work/cliques"
"$work/cliques" | tee "$work/counts"
grep -Fxq 'Anchored strong 7-cliques: 1407664' "$work/counts"
grep -Eq '^strong=8: .*uniq_15parts=65 \(with_sym=58, without_sym=7\)$' "$work/counts"
grep -Eq '^strong=10: .*uniq_15parts=4 \(with_sym=4, without_sym=0\)$' "$work/counts"
test "$(grep -Ec '^strong=(9|11): .*uniq_15parts=0 ' "$work/counts")" -eq 2

python3 -O algebra/small_graphs.py
algebra=(python3 -O algebra/verify_ef835_r1.py)
"${algebra[@]}" --self-test | tee "$work/algebra"
grep -q '^VIOLATION: even k=2: weak duality violated' "$work/algebra"
grep -q '^VIOLATION: k=2 witness triple' "$work/algebra"
grep -qx CONTROL_OK "$work/algebra"
"${algebra[@]}" --emit-constants "$work/algebra.json"
cmp algebra/constants.json "$work/algebra.json"
echo 'Gate-0 certificates and controls passed'
