# Algorithmic Monoculture in Financial Markets
## Price Discovery, Liquidity Freezes, and Fire Sales

Ronak Patel · Avon Labs · Superintelligence and the Global Economy III

Read `Manuscript.pdf` for the economic models, proofs, numerical examples and declaration map. The experiments use separate pricing and stress mechanisms. The dealer fold requires an informed-to-potential-liquidity mass ratio below one. Restoring the upper branch can leave zero fixed. Convergence of losses guarantees survival only with an adequate capital cushion.

### Contents

- `AsiLiquidityFragility/Auction.lean` derives equilibrium, profits, signal floors, block replication and limits.
- `AsiLiquidityFragility/Dealer.lean` classifies clipped fixed points and proves the adjustment, derivative, mass jump and intervention results.
- `AsiLiquidityFragility/Cascade.lean` proves the sharp propagation bound, convergence, solvency criterion and finite exhaustion.
- `AsiLiquidityFragility.lean` imports all modules and checks all six auction rows and concrete dealer and cascade examples.
- `audit.py` generates dependency queries and validates each named theorem and lemma. `lean_check.log` records the results.
- `verify_primary.py` checks identities, limits, signs, phase diagrams and numerical examples. `primary.log` records the counts.

The kernel proofs begin with deterministic inputs. Gaussian projection, the interpretation of binary order probabilities, the construction of the exposure matrix and the economic modeling assumptions are explained in the paper. The examples are analytical scenarios without empirical calibration.

### Proof map and independent checks

- Results 1–2 use `impactDecreases` for strict impact monotonicity when n > 1 and `bridge` for the residual form in Result 2.
- Result 6 uses `spreadJump` for both half-spread limits and their strict ordering. The one-sided dynamics at the fold have a text proof only.
- Result 7 combines `rescue`, `uniqueActive`, `adjustment`, `twoBranches`, `unitLoad`, `collision`, `freeze`, `stability`, `multiplier` and `frozen`. The text assembles the infimum arguments.
- Result 8 uses `network` for sufficiency, `divergence` for a positive common seed at G ≥ 1, and `simultaneous` for joint attainment. The 1/N boundary uses a fixed diagonal and increasing row sums. Row normalization removes the overlap dependence. Lean's `a` is α in `gain` and `caps`, α(ℓ−1) in `step`, `network` and `robust`, and G in `finiteLoss`, `survival` and `wipeout`.
- The referee independently derived the tests in `verify_independent.py` from model primitives. The original `independent.log` records 54,759 checks. `REFEREE_REVIEW_R1.md` describes the pre-revision version. The independent script uses the original variable names.

### Reproduction

Use Lean and Mathlib v4.33.1 with the pinned manifest, Python 3.12 with SymPy 1.14.0 and NumPy 2.5.5, Tectonic and Poppler. Verify the distributed files before rebuilding. PDF metadata can vary between compilations.

```sh
sha256sum -c SHA256SUMS.txt
source env.sh
nice -n 15 lake build --offline
python3 audit.py > lean_check.log
python3 verify_primary.py > primary.log
python3 verify_independent.py > .lake/independent-rerun.log
cmp independent.log .lake/independent-rerun.log
tectonic manuscript.tex
mv manuscript.pdf Manuscript.pdf
pdfinfo Manuscript.pdf
pdftotext Manuscript.pdf -
```

The offline build requires locally available dependency checkouts and compiled Mathlib artifacts. On a fresh machine install the pinned toolchain, source the environment, run `lake exe cache get` with network access to populate dependencies, then run the offline build. Tectonic may fetch fonts and packages on first use. Install the Python dependencies in an isolated environment with `python3 -m pip install sympy==1.14.0 numpy==2.5.5`.

Exclude `.lake/` from release archives and checksums. It can contain local caches and links to shared dependencies. Also exclude the checksum manifest from its own digest list. From the package root, regenerate the manifest with GNU tools.

```sh
find . -path ./.lake -prune -o -type f ! -name SHA256SUMS.txt -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
```

The paper is licensed under CC BY 4.0. Original software and accompanying documentation use the MIT license. See `LICENSE`.
