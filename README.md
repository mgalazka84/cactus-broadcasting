# Telephone broadcasting on cactus graphs

These scripts reproduce the finite checks for *An efficient approximation scheme for telephone broadcasting on cactus graphs*. They test the block construction and the deadline arguments separately. They do not implement the full approximation scheme, solve a linear program or establish a running-time bound.

## Reproduce the results

Use Python 3.10 or later with assertions enabled. Only the standard library is needed. All inputs are generated locally. The reference outputs were obtained with CPython 3.12.16.

```sh
python3 check_cacti.py 8
python3 check_rounding.py
```

For a quick first pass, run `python3 check_cacti.py 6`. Generating canonical representatives tries all permutations inside each degree class, so larger orders can be expensive. The graph script checks the two illustrated schedules on every run, then applies the order limit to the exhaustive search.

The expected outputs are [cacti-8.txt](expected/cacti-8.txt) and [rounding.txt](expected/rounding.txt). On a system with `diff`, compare a new run with the recorded results using

```sh
python3 check_cacti.py 8 > cacti.out && diff -u expected/cacti-8.txt cacti.out
python3 check_rounding.py > rounding.out && diff -u expected/rounding.txt rounding.out
```

## What is checked

| Input or result | Check |
| --- | --- |
| Figures 1 and 3 | Rebuild the relative deadlines from vertex labels and replay each round. Compute the three contributions at the shared vertex in the two-source example. |
| Figure 2 | Round 940 to 960 on the first band and decompose the prefix into aligned intervals covering 4, 2 and 1 cells. |
| Table 1 | Enumerate the eight integral choices. The smallest possible stretch is 6/5 despite feasible fractional counts. |
| Table 2 | Compare a recurrence on informed vertex sets with an exhaustive block computation. Replay the exact and relaxed schedules for every nonempty source set of every representative. |
| Representative exchange | Test 7,025 feasible selections on a small grid. In 365 inputs, some count beyond the cutoff increases. |
| Dyadic rounding | Use rational arithmetic on 150 feasible fractional inputs with seed 40840. Check column bounds, group sums, interval discrepancies and the final ranks. |

The graph enumeration counts one representative of each unlabelled connected cactus, including trees. For each representative, every nonempty vertex subset counts separately, even if an automorphism maps it to another subset. Up to eight vertices this gives 291 graphs, 57,747 graph/source-set pairs and 115,494 schedule replays in the exhaustive loop.

In the graph output, `relaxed_earlier` counts accepted horizons strictly below the optimum. The column `relaxed_longer` counts reconstructed schedules longer than the optimum. Both columns use the relaxed local factor 3/2 and depend on the order in which witnesses are selected.

## Provenance

The verification code was prepared with OpenAI ChatGPT (Codex, GPT-6 family). The two scripts have the same executable content as the copies in Online Resource 1. The journal copies also carry the submission headers.
