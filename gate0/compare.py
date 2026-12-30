"""Compare the two starter enumerations without assuming common row labels."""
import gzip
from pathlib import Path
from cyclic import verify_835_r1 as cyclic
from patterned import verify_835 as patterned


def main():
    starters = patterned.enum_starters_p(17)
    with open(Path(patterned.DATA_DIR) / "all69_parts.txt") as stream:
        classes = {cyclic.canonical(tuple(starters[int(i)] for i in line.split()))
                   for line in stream}
    census = {tuple(map(cyclic.starter, rows)) for rows in cyclic.read("census.json")}
    if classes != census:
        raise ValueError("partition catalogs disagree")

    center = tuple((x, 17 - x) for x in range(1, 9))
    pairs = {}
    for pair, tables in zip(cyclic.read("tasks.json"), cyclic.read("tables.json"), strict=True):
        m, n = map(cyclic.starter, pair)
        if center in (m, n):
            pairs[n if m == center else m] = tables
    matched = set()
    with gzip.open(Path(patterned.DATA_DIR) / "sym_14strong_tables.txt.gz", "rt") as stream:
        for header in stream:
            _, _, index, count = header.split()
            rows = [list(map(int, next(stream).split())) for _ in range(int(count))]
            for u in range(1, 17):
                neighbor = cyclic.scale(starters[int(index)], u)
                if neighbor in pairs:
                    perm = cyclic.SCALE_MAP[u]
                    if sorted(sorted(perm[t] for t in row) for row in rows) != pairs[neighbor]:
                        raise ValueError("pair table catalogs disagree")
                    matched.add(neighbor)
    if not matched or matched != {m for m in pairs if cyclic.check_starter(m)}:
        raise ValueError("missing common domain")
    print("Catalog agreement for", len(classes), "classes and", len(matched), "shared domains")


if __name__ == "__main__":
    main()
