set -eu
python3 batch.py prepare
run_pair() {
    set -eu
    k=$1
    ./enum < "$k.in" >"$k.out" 2>"$k.log"
    ./replay < "pairs$k" >"$k.rep" 2>"$k.rep_log"
    echo "completed $k"
}
export -f run_pair
seq 0 48 | xargs -P 6 -n 1 bash -c 'run_pair "$1"' _
python3 batch.py collect > inventory.txt
