# Independent review suite (RFC 0029, COMPAT3)

Written after the first freeze of the suite, without reading `src/oracle`. Every expectation comes from Python integers.

- `exchange.py`: a model of two ERC-20s, a pool and a router, and 34 histories run on it in both token orders.
- `programs.py`: expected results for the 18 program pairs in `cases/programs/`.
- `fuzz.py`: random paired programs. The suite keeps seeds 1 to 12; `python3 fuzz.py DIR FIRST COUNT` writes more.
- `generate.py` rewrites `inventory/` and the case files. It is deterministic and needs only Python 3.9.
- `reconcile.py SUITE OUT` recounts any `compat` report from the case and inventory files alone.

The paths assume this directory is `compat/review` in a checkout. From the root, after the setup in `compat/README.md`:

```sh
python3 compat/review/generate.py
target/debug/barchan compat --suite compat/review --gate declared --out out/review
python3 compat/review/reconcile.py compat/review out/review
```
