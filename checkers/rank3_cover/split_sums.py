#!/usr/bin/env python3
"""Compare split runs of cover3 with the unsplit run of the same shapes.

usage: python3 split_sums.py REFERENCE.err PART.err [PART.err ...] [--chunks B]

Both programs write one line per shape to stderr:
  END shape=<i> ... reached=<a> processed=<b> private_nodes=<c> leaves=<d> violations=<e> undecided=<f> ... generated=<g> transversals=<h> ...
For every shape the parts must give the unsplit line again: `reached` equal to the reference in every
part, and the sums over the parts of private_nodes, leaves, violations and undecided equal to the reference.
Tuple split (parts of the tuples of a shape): the numbers of processed tuples add up to `reached`.
Chunks of the first pass (--chunks B): every tuple is processed in every chunk, so each part has
processed = reached, and the chunk sizes (transversals) add up to the transversals of the reference.
Standard library only.
"""
import sys

SUMMED = ("private_nodes", "leaves", "violations", "undecided")


def read(path):
    rows = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            if not line.startswith("END "):
                continue
            rec = {}
            for tok in line.split()[1:]:
                k, _, v = tok.partition("=")
                if v.lstrip("-").isdigit():   # part=0/1 and similar fields are skipped
                    rec[k] = int(v)
            rows[rec["shape"]] = rec
    return rows


def main(argv):
    chunks = None
    if argv and argv[-1].startswith("--chunks="):
        chunks = int(argv[-1].split("=", 1)[1])
        argv = argv[:-1]
    if len(argv) < 2:
        sys.exit(__doc__)
    ref = read(argv[0])
    if not ref:
        sys.exit("no END line in " + argv[0])
    parts = [read(p) for p in argv[1:]]
    bad = 0
    for shape, r in sorted(ref.items()):
        ps = [p.get(shape) for p in parts]
        if any(p is None for p in ps):
            print("shape %d missing in a part" % shape)
            bad += 1
            continue
        if any(p["reached"] != r["reached"] for p in ps):
            print("shape %d: reached differs" % shape)
            bad += 1
        if chunks is None:
            if sum(p["processed"] for p in ps) != r["reached"]:
                print("shape %d: processed does not add up to reached" % shape)
                bad += 1
        else:
            if any(p["processed"] != r["reached"] for p in ps):
                print("shape %d: a chunk does not process every tuple" % shape)
                bad += 1
            if sum(p["transversals"] for p in ps) != r["transversals"]:
                print("shape %d: chunk sizes do not add up to the transversals" % shape)
                bad += 1
        for k in SUMMED:
            if sum(p[k] for p in ps) != r[k]:
                print("shape %d: sum of %s differs" % (shape, k))
                bad += 1
    print("split check: %d shapes, %d part logs%s, mismatches %d"
          % (len(ref), len(parts), "" if chunks is None else ", %d chunks" % chunks, bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main(sys.argv[1:])
