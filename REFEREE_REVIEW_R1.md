Verdict: REQUEST_CHANGES
Blockers: 5 (P0: 0, P1: 1, P2: 4)

# Referee Report R1: Mathematics and Lean 4.33.1

**Paper:** *Algorithmic Monoculture in Financial Markets: Price Discovery, Liquidity Freezes, and Fire Sales* (Superintelligence and the Global Economy III). The brief calls it "Algorithmic Monoculture, Adverse-Selection Liquidity Freezes, and Correlated Fire-Sale Cascades in Superintelligent Financial Markets". The shipped title is the same in `manuscript.tex`, `Manuscript.pdf`, `README.md` and `zenodo-metadata.json`.
**Scope:** `AsiLiquidityFragility.lean`, `AsiLiquidityFragility/{Auction,Dealer,Cascade}.lean`, `manuscript.tex` / `Manuscript.pdf`, `README.md`, `zenodo-metadata.json`, `LICENSE`, `SHA256SUMS.txt`, `lakefile.toml`, `lake-manifest.json`.
**Referee artifacts:** `verify_independent.py` (written from scratch; it does not import `verify_primary.py`) and `independent.log`.

---

## Executive Summary

The mathematics is correct. I found no errors in any theorem, proof, limit, table entry or worked example. The Lean development is clean:
- It builds with 0 errors and 0 warnings, including a fresh compile of each file.
- It contains no forbidden tokens.
- All 50 named theorems depend only on `[propext, Classical.choice, Quot.sound]`. I confirmed this with my own `#print axioms` file, and its output matches `lean_check.log` line for line.

The Lean statements match the paper's equations closely:
- **Auction:** the trader FOC, global strict optimality, the regression rule λ = Cov(v,Y)/Var(Y), the two-way equilibrium characterization, profit and posterior variance, the n → ∞ floor, the m-cluster formula and the σ → 0⁺ limits.
- **Dealer:** the clipped Glosten–Milgrom participation map, the full fixed-point diagram, the fold normal form, the derivative at equilibria, the basins and the mass jump.
- **Cascade:** the common and zero-sum modes, the sharp ∞-norm bound with an attaining vector, and the sharp robust-solvency criterion. The robust-solvency criterion handles the `tsum` junk-value problem correctly by carrying `Summable` in the statement.

All hypotheses are non-vacuous. The author's root module and my extra Lean witnesses instantiate every theorem with concrete parameters.

My independent Python re-derivation passes 54,759 checks. It works from model primitives:
- covariance matrices built from independent shocks;
- symbolic FOC and regression solved with SymPy;
- Monte Carlo runs of the Gaussian auction and of the dealer order flow;
- exact classification of the fixed-point diagram on a rational grid, plus a 400-point float sign-change scan;
- simulated basins and fold dynamics;
- exact and numerical spectra of W, cascade iteration with random seeds, and the sharp solvency threshold.

Every number in all three tables and in all worked examples is reproduced exactly.

I am still requesting changes, for four reasons:
1. The paper omits the closest prior art for two of its three models (P1-1).
2. The formalization map overstates coverage of two "only if" directions (P2-1).
3. Several text-only claims sit next to formalized ones without being marked (P2-2).
4. Notation collisions and a disclosure that appears only once make the mapping and the headline interpretation harder to audit (P2-3, P2-4).

All five items can be fixed in one revision round. None of them affects correctness.

---

## Lean & Build Audit Table

| Check | Command / method | Result |
|---|---|---|
| Toolchain | `lean-toolchain` | `leanprover/lean4:v4.33.1` ✅ |
| Mathlib pin | `lakefile.toml` `rev = "v4.33.1"`; manifest rev `0df444a3…` | ✅ |
| Build | `source env.sh && nice -n 15 lake build --offline` | `Build completed successfully (1993 jobs)`, exit 0, no warnings ✅ |
| Fresh per-file compile | `lake env lean <file>` for all 4 files | exit 0, empty output (0 errors, 0 warnings) ✅ |
| Forbidden tokens | grep for `sorry admit axiom native_decide unsafe implemented_by partial opaque set_option extern macro elab notation instance attribute local decreasing_by termination_by private protected @[` | none found ✅ |
| Declaration kinds | grep for `^(lemma|def|abbrev|structure|class|inductive)` | only plain `def`s (`row, denom, beta, impact, payoff, Market, residual, enter, mid, cut, gap, low, high, mode, step, gain, wave`); no `lemma` ✅ |
| Theorem count | `^theorem` | 16 (Auction) + 19 (Dealer) + 12 (Cascade) + 3 (root) = **50** ✅ |
| Axioms (independent) | my own `RefereeAxioms.lean` with `#print axioms` on all 50 | all `[propext, Classical.choice, Quot.sound]` ✅ |
| Axioms vs `lean_check.log` | set diff and line diff | identical (50/50) ✅ |
| Extra non-vacuity witnesses (referee) | `floorGap, discovery, frozen, liquid, roots, freeze, increasing, bound, finiteLoss, survival, wipeout, auction` (n=8, ρ=1/2 table row), `equilibrium` (n=8, ρ=1 table row ⇒ `Market … (1/2) (1/9)`), and a genuinely moving `basin` path (f₀ = 1/8 < x₋) | all typecheck ✅ |
| `lakefile.toml` | `autoImplicit = false`, `relaxedAutoImplicit = false`, name `asi_liquidity_fragility` | ✅ |
| `lake-manifest.json` | `"name": "asi_liquidity_fragility"`, no template names left over | ✅ |
| `SHA256SUMS.txt` | `sha256sum -c`; coverage diff against `find … -prune .lake` | 17/17 OK; coverage exact; `.lake/` and the manifest itself excluded ✅ |
| PDF vs source | rebuilt `manuscript.tex` with tectonic, diffed `pdftotext` output | identical; no undefined references or citations, no `??` ✅ |
| Leak scan (PDF and every shipped file) | `D-NNNN`, `C-NNNN`, `/home`, `ronak_`, Tailscale `100.x`, `boxsmall`, `omarchy`, AI agent/model names, internal path names | none (the only hits are ordinary uses of "agents") ✅ |
| Author's Python | `python3 -I verify_primary.py` (SymPy 1.14.0, Py 3.12) | reproduces `primary.log` byte for byte ✅ |

---

## Theorem-by-Theorem Mathematical & Statement-Fidelity Audit

### Thm 1: Intensity invariance and profit (A: `payoff`, `Market`, `strictResponse`, `responseFOC`, `auction`, `equilibrium`, `outcomes`, `accounting`)
- **Objective.** With D = F+t, E[v|s]=Fs/D and E[Σ_{j≠i}s_j|s]=(B−D)s/D, I derived these from the full primitive covariance for n=1..5. The scaled objective is z[(F−λβ(B−D))s−λDz], which is exactly Lean's `payoff`.
- **FOC.** The FOC λβ(B+D)=F is `responseFOC`; the Lean proof perturbs at s=1, as the text does. The deviation loss λD(z−βs)² gives `strictResponse`, which proves strict global optimality for every s.
- **Regression.** λ = nβF/(nβ²B+U²) is encoded in `Market`. I recomputed Cov(v,Y) and Var(Y) from the full covariance matrix and they match.
- **Equilibrium.** `auction` proves both directions of β* = U/√(nD), λ* = F√(nD)/(UA). The system's other root is (−β*, −λ*) with λ < 0, which concavity excludes; see Minor M1.
- **Posterior variance and profit.** V_n = F − λ*nβ*F = F(F+[2+(n−1)ρ]t)/A and Π_n = nβ*(F−λ*β*B) = FU√(nD)/A = λ*U² = nλ*β*²D. `outcomes` covers both. I verified Var(v|Y) and Cov(s_i,Y) = βB from primitives, and Monte Carlo with 4·10⁵ draws per case agrees within 2–3%.
- **Comparative statics.** ∂β*/∂ρ = 0, and ∂λ*/∂ρ = −(n−1)tF√(nD)/(UA²) < 0 for n ≥ 2. This holds but is not formalized; see P2-2.
- **Fidelity:** exact. **Non-vacuity:** `auctionWitness` (n=2, ρ=1/2), plus my n=8 witnesses.

### Thm 2: Depth and the information floor (A: `floorGap`, `discovery`, `diverse`, `monoculture`, `depth`, `bridge`)
- V_n = F(na+c)/(n(F+a)+c) with a=ρt and c=F+(2−ρ)t. `bridge` ties this to the row form.
- The excess over the floor is F²c/[(F+a)A] > 0.
- The limits are lim V_n = Fa/(F+a) and λ* → 0 (`depth`).
- "Only ρ=0 gives perfect aggregation" follows from `diverse` (ρ=0 → 0) together with `monoculture` (positive floor for 0<ρ≤1).
- **Fidelity:** exact.

### Cor 3: Equal deployment blocks (A: `cluster`, `clusterLimit`)
- **Primitive check.** I built the explicit block covariance for m ≤ 3, k ≤ 4. Every row sums to mkF+kt, and Var(Σs) = (mk)²F+mk²t.
- **Formula.** V_{m,k} = F(kt+D)/(k(mF+t)+D) > Ft/(mF+t), with excess mF²D/[(mF+t)(k(mF+t)+D)].
- **Equivalence.** Equicorrelation with ρ=(k−1)/(n−1) gives the same row sum, as the proof says.
- **Lean scope.** The variance input is a ring identity, as the paper discloses. `clusterLimit` proves the strict gap and the limit as k → ∞.
- **Fidelity:** exact.

### Cor 4: Precision limit (A: `precision`, `profitLimit`)
- SymPy limits as σ ↓ 0 give (U/√(nF), √(nF)/(U(n+1)), F/(n+1), U√(nF)/(n+1)), matching Lean component by component.
- The remark on the common-error endpoint (t=b, ρ=1, floor Fb/(F+b)) is verified. See P2-3 for the clash on the symbol b.
- **Fidelity:** exact.

### Thm 5: Complete freeze diagram (D: `quote`, `frozen`, `liquid`, `roots`, `twoBranches`, `collision`, `freeze`, `uniqueActive`, `unitLoad`, `noBranch`, `jump`)
- **Map.** Bayes from primitives gives P(high|buy) = (qI+L/2)/(I+L) (Monte Carlo error < 0.003), so h(L) = V(2q−1)I/(2(I+L)), which is `quote`. The uniform-benefit participation map equals T(x) = max{0, 1−gp/(p+x)}.
- **Quadratic.** The fixed-point condition is x²−(1−p)x+p(g−1)=0. Its discriminant is 4J, with J = b²−p(g−1) = p(C−g) and C−1 = (1−p)²/(4p).
- **Diagram.** I classified it exactly on a 7×12 rational (p,g) grid that includes g=C, and with a 400-point float scan:
  - zero is fixed ⇔ g ≥ 1;
  - g<1 gives a unique x₊;
  - g=1 gives the positive root 1−p if and only if p<1;
  - p ≥ 1 with g ≥ 1 is frozen;
  - p<1 with 1<g<C gives 0<x₋<b<x₊<1;
  - g=C gives coalescence at b;
  - g>C leaves only zero.
- **Jump.** `jump` gives L·x₊ → L·b as g ↑ C and zero mass above C.
- **Fidelity:** exact. The condition 0 < Ψ < 1 for a discontinuous freeze at positive volume is correctly carried by `twoBranches`, `collision` and `basin` (all assume p<1), and `noBranch` proves that it is needed.

### Thm 6: Basins under repeated entry (D: `increasing`, `adjustment`, `drift`, `stability`, `multiplier`, `basin`)
- **Basins.** `adjustment` gives convergence to a fixed point with the monotone direction fixed by the first step; `basin` gives the two basins. I simulated 150 random (p,g) pairs in the three-equilibrium region with 8 starting points each, up to 20,000 steps. Every path was monotone and converged to 0 when x₀<x₋ and to x₊ when x₀>x₋.
- **Multiplier.** `multiplier` gives T′(x*) = (1−x*)/(p+x*) via `HasDerivAt`. Finite differences confirm the value, and it is above 1 at x₋ and below 1 at x₊.
- **Fold normal form.** `foldForm` is (p+x)(T−x) = p(C−g)−(x−b)²; I re-derived it symbolically.
- **Fidelity:** exact for the theorem.

The paragraph after the theorem makes three more claims:
- the fold attracts from above;
- states below b decay to zero;
- the half-spread jumps from H(1−b) to HC.

All three are true (I verified them numerically) but none is formalized. See P2-2.

### Thm 7: Accuracy intervention (D: `rescue`, plus `uniqueActive`, `adjustment`, `twoBranches`)
- `rescue` proves the equivalence Γ_eff<z ⇔ δ > q−(½+Hz/V); I checked it exactly on 500 random rational cases.
- **Worked example (I=1, L₀=4, V=4, H=1).** C=25/16, b=3/8. The thresholds are 7/64 (z=C) and 1/4 (z=1), and the mass loss is 3/2. Exact checks just above and at each threshold confirm both infimum claims: an attracting branch appears only for δ > 7/64, and re-entry from zero happens only for δ > 1/4.
- The "infimum" (necessity) part also depends on `collision`/`freeze`/`stability` (no strictly attracting positive branch for g ≥ C) and on `frozen` (zero stays fixed for g ≥ 1). The mapping table does not list these; see P2-1.

### Thm 8: Exact stability radius (C: `step`, `common`, `contrast`, `bound`, `radius`, `finiteLoss`, `synchronized`, `network`)
- **Balance sheet.** ℓE−d−ℓ(E−d) = (ℓ−1)d, checked exactly.
- **Spectrum.** W has eigenvalue M=1+(N−1)r once and 1−r with multiplicity N−1 (exact SymPy for N ≤ 5, numpy for N ≤ 10). The maximum absolute row sum is M.
- **Lean coverage.** `common` and `contrast` are the two modes. `bound` and `network` give the wave bound sG^j and a summable total ≤ s/(1−G). `synchronized` and `finiteLoss` give attainment by the common seed.
- **Random seeds.** Over 300 random (N, r, a, seed) cases, the cumulative loss stays ≤ s/(1−G) with equality at the common seed. When G ≥ 1, common waves never fall below the seed.
- **Gap.** The theorem says loss series converge "exactly when G<1". Lean proves only sufficiency as a named statement; see P2-1.

### Thm 9: Sharp leverage and overlap limits (C: `caps`, `robust`, `survival`, `network`, `finiteLoss`, `wipeout`)
- **Robust solvency.** `robust` states (∀ seed ∈ [0,s]^N: Summable ∧ E−Σ' > 0) ⇔ G < 1−s/E, and it is sharp.
  - Numerically, at G = 0.97·(1−s/E) every seed survives, and at 1.03·(1−s/E) the common seed fails.
  - No random seed does worse than the common seed.
- **Caps.** `caps` (leverage cap and overlap cap, for general z) checks out on 2,000 random rational cases.
- **Variable convention.** In `gain`/`caps`, Lean's `a` is α. In `step`/`network`/`robust`, it is α(ℓ−1). The mathematics is consistent, but the double meaning is undocumented; see P2-3.

### Cor 10: Isolated solvency and common failure (C: `separation`, `synchronized`)
- The hypotheses are non-vacuous: N=3, α=1/4, ℓ=3, s=1/4, E=1 gives α(ℓ−1)=1/2 < 3/4 and G=3/2 ≥ 1 at r=1.
- Exact replay of the example:
  - net seed is 1/4;
  - at r=0 the total loss is 1/2;
  - at r=1 the waves are 1/4, 3/8, 9/16, and their sum 19/16 crosses equity in round 3.
- Table: (r,G) = (0,½), (¼,¾), (½,1), (1,3/2). Terminal equity is ½ for r=0 and 0 (limit) for r=¼. Exhaustion takes exactly 4 waves at r=½ and 3 waves at r=1.
- Over a 101-point r grid, the interval ¼ ≤ r < ½ separates convergence from robust solvency.
- The boundary at full synchronization is 1/N of the diverse value.

### Witnesses (R: `auctionWitness`, `dealerWitness`, `lossWitness`)
All three are correct and agree with the tables. Only one of the six auction-table rows has a Lean witness. The other five are checked in Python (mine and the author's), and I added an n=8, ρ=1 Lean witness in scratch.

### Bibliography check
The ten references have correct authors, years, venues, volumes and pages:
- AOT 2015, AER 105:564–608
- BP 2009, RFS 22:2201–2238
- CK 1994, Ecta 62:695–704
- DMU 2022, JBF 140:106290
- FV 1996, JF 51:1437–1478
- GM 1985, JFE 14:71–100
- HS 1992, JF 47:247–270
- KR 2021, PNAS 118:e2018340118
- Kyle 1985, Ecta 53:1315–1335
- Pagano 1989, RES 56:269–287

How the cited works are described is accurate. What is missing is prior art; see P1-1.

---

## Independent Verification Summary (`verify_independent.py` → `independent.log`)

`PASS 54759 independent checks` (SymPy 1.14.0, NumPy 2.5.5, Python 3.12; about 30 s)

| Section | Checks | Content |
|---|---:|---|
| A1 | 109 | covariance from independent shocks (n=1..5); projections; symbolic FOC; regression; solving the equilibrium system (positive root unique, other root has λ<0); V_n, Π_n, Cov(s_i,Y); ∂β/∂ρ=0 and ∂λ/∂ρ<0 |
| A2 | 24,672 | excess and limits; λ→0; deviation-loss identity; 300 random global-optimality grids; explicit block covariances (m≤3, k≤4); block ⇔ equicorrelation with ρ=(k−1)/(n−1); σ→0⁺ limits; common-error floor |
| A3 | 9 | Monte Carlo of the Gaussian auction (3 parameter sets × slope, residual variance, profit) |
| A4 | 10 | auction table, all six rows exact; narrative inequalities; witness numbers |
| B1 | 801 | Bayes quote and bid from primitives; Monte Carlo of P(high\|buy); participation map from uniform benefits |
| B2 | 583 | quadratic, J, discriminant, fold form, multiplier identities; exact rational diagram classification; 400-point float sign-change scan |
| B3 | 3,036 | basin simulations; finite-difference multipliers; fold dynamics from above and below; jump in mass and half-spread |
| B4 | 514 | dealer example (C, b, Γ, fixed points, thresholds 7/64 and 1/4, loss 3/2); `rescue` equivalence; infimum checks near each threshold |
| C1 | 11,201 | leverage accounting; spectra (exact and numerical); ∞-norm; random-seed cumulative bound and attainment; G≥1 non-decay |
| C2 | 13,824 | radius and caps equivalences; robust sharp threshold; worked example and table; interval ¼≤r<½; separation witness |

---

## Numbered Findings

### P0: Blockers to correctness or integrity
None.

### P1: Substantive / claim-fidelity issues

**P1-1. The closest prior art for the dealer model and the cascade model is missing, and the novelty framing leans on that gap.**
- **Cascade (§7–8).** The operator d^{j+1} = α(ℓ−1)·W·d^j comes from leverage targeting with sales (ℓ−1)d and linear price impact spread through overlapping holdings. This is the vulnerable-banks fire-sale framework of Greenwood, Landier and Thesmar (2015, *JFE* 115, "Vulnerable banks"). Related work includes Cifuentes, Ferrucci and Shin (2005, *JEEA*, "Liquidity risk and contagion") and Duarte and Eisenbach (2021, *JF*, "Fire-sale spillovers and systemic risk"). The manuscript cites Brunnermeier–Pedersen and Acemoglu–Ozdaglar–Tahbaz-Salehi, but neither is the source of this operator.
- **Dealer (§5–6).** Multiple equilibria arise when uninformed participation depends on an adverse-selection spread, which in turn depends on the informed share. That is the subject of Dow (2004, *Journal of Business* 77, "Is liquidity self-fulfilling?"); Admati and Pfleiderer (1988, *RFS*) on discretionary liquidity traders is also relevant. The sentence "Pagano studies a feedback … through volatility. Here the feedback runs through the informed share of trading" therefore implies a novelty that Dow's work already covers.
- **Auction (§3), lower priority.** The static one-shot N-insider Kyle model with correlated noisy signals is the first-auction special case of Foster and Viswanathan (1996), which is cited, and is close to Back, Cao and Willard (2000, *JF*). Say so explicitly instead of describing FV only as "strategic forecasting".
- **Required action.**
  1. Add these references, after checking volume and page details against the publisher records.
  2. Rewrite §2 so that each model is presented as a specialization or extension of its antecedent.
  3. State precisely what is new. My reading:
     - the global classification and basins of the clipped participation map, with a saddle-node at strictly positive volume and the hysteresis result;
     - the sharp robust-solvency threshold G < 1−s/E with an attaining seed;
     - the residual-floor and block-replication formulas in the exchangeable structure;
     - the machine-checked proofs.

### P2: Clarity / packaging / disclosure issues

**P2-1. The formalization map overstates Lean coverage of two "only if" directions.**
- **(a) Thm 8, convergence "exactly when G<1".** Sufficiency is `network`. Necessity has no named Lean theorem: it exists only as an internal step in the proof of `robust`, which combines `synchronized`, `wipeout` and an unnamed "unbounded nonnegative partial sums ⇒ not summable" step.
- **(b) Thm 7, the two "infimum" claims.** These need the facts that no strictly attracting positive branch exists for g ≥ C, and that zero stays fixed for g ≥ 1. They rest on `collision`, `freeze`, `stability`, `multiplier` and `frozen`, none of which appears in row 7 of the table.
- **Required action.** Do one of the following:
  - add a Lean theorem such as `convergence_iff : (∀ x, Summable (fun t => wave r a x t i)) ↔ a*mode N r < 1`, under the same sign hypotheses, and list the extra declarations in rows 7 and 8; or
  - state in the Boundary paragraph that these necessity directions are assembled in the text from the listed lemmas.

**P2-2. Text-only claims sit next to formalized ones without being marked as text-only.** I verified each of these numerically and all are correct, but none has a Lean statement:
- **(i)** Abstract and §3: "increasing the common share … reduces price impact" (∂λ*/∂ρ < 0 for n ≥ 2, t > 0).
- **(ii)** §6 paragraph after Thm 6: at g=C, the critical point attracts from above and states strictly below b decay to zero.
- **(iii)** §6: the half-spread jumps from H(1−b) to HC.
- **(iv)** Thm 8: "attained simultaneously". The attainment itself is formal (`synchronized` + `finiteLoss`), but the simultaneous equality across institutions is not stated in Lean.

The Boundary paragraph ("Lean … proves the convergence and basin statements") can be read as covering (ii).
- **Required action.** Either add short Lean lemmas, or list (i)–(iii) explicitly as text derivations in the Boundary paragraph. Suggested lemmas:
  - (i): antitonicity of `denom` in `r` for `n ≥ 1, t > 0`, giving antitonicity of λ*;
  - (ii): from `adjustment` + `collision` + `foldForm`;
  - (iii): two `field_simp` identities.

**P2-3. Notation collides across sections and between the paper and the Lean code.**
- *b* is the common-error variance in the remark after Cor 4 and (1−p)/2 in §5.
- *D* is F+t in §3 and the gross shocks D_i in §7.
- *I* is the informed mass in §5 and the identity I_N in §7.
- *a* is ρt in Thm 2 and α(ℓ−1) in §7.
- *c* is F+(2−ρ)t in Thm 2 and the first-loss buffer in §7.
- *s* is the signal and also the seed bound.
- *z* is the order size and also the intervention target.
- In Lean, `a` means α in `gain`/`caps`/`radius`/`separation` and α(ℓ−1) in `step`/`bound`/`network`/`robust`/`synchronized`. A reader checking Thm 9 against `caps` versus `robust` must work this out alone.
- **Required action.** Rename the colliding symbols in the manuscript (for example κ for the common-error variance, Δ_i for gross shocks, 𝟙/Id for the identity, a separate letter for the buffer and the target). Add one sentence to §10 documenting the Lean convention for `a` in `gain` versus `step`.

**P2-4. The modeling choice behind the headline "1/N" result is disclosed only once, in §2.** W = (1−r)I + r𝟙𝟙ᵀ keeps the diagonal fixed. Raising overlap therefore also raises total exposure, which in effect shrinks aggregate market depth. Under a row-normalized W the stability radius would not depend on r. The paper says this in §2 ("The result would change under row normalization"). It does not repeat it at Thm 8, at the sentence "At full synchronization the admissible impact boundary falls to 1/N", or in the abstract ("synchronized deleveraging multiplies the worst-case propagation of a loss by the row sum"). A reader of those passages will attribute the whole 1/N effect to synchronization.
- **Required action.** Add one sentence next to Thm 8 and the 1/N statement, and a short clause in the abstract or introduction. It should say that W is not row-normalized, that the r-dependence combines overlap with added aggregate exposure, and what changes under normalization.

### Minor notes (non-blocking)

- **M1.** Thm 1's qualifier "with a strictly concave trader objective" is not needed. With λ ≤ 0 there is no best response at all, and the system's other root is (−β*, −λ*) with λ* > 0, which is excluded. The theorem can claim uniqueness among all symmetric linear equilibria, adding one sentence to the proof.
- **M2.** Row 1 of the mapping table lists `bridge`, which serves Result 2 (the residual form).
- **M3.** Starting every section on a new page (`\newpage`) leaves most of the 11 pages half empty. Consider removing it for the journal version.
- **M4.** The `audit.py` token scan does not look for `lemma`, `instance`, `macro` or `notation` declarations, and its declaration count uses only the `theorem` keyword. None of these occurs today (I checked), but the audit would silently miss a future `lemma`.
- **M5.** Lean witnesses cover one auction-table row. My n=8, ρ=1 `equilibrium` instance typechecks; consider adding all six rows to the root module.
- **M6.** `zenodo-metadata.json` has a single `license: cc-by-4.0`; the MIT terms for the code appear only in `description` and `LICENSE`. This is acceptable for Zenodo, but consider adding `version` and `publication_date`.
- **M7.** The referee files (`verify_independent.py`, `independent.log`, `REFEREE_REVIEW_R1.md`) are not in `SHA256SUMS.txt`. Either regenerate the manifest with the README command or keep these files out of the release archive.
- **M8.** The Lean statements are more general than the paper in harmless ways: `n : ℝ` in `auction`, no `r ≤ 1` in `equilibrium`, `s < E` not assumed in `robust`. Nothing needs to change, but a sentence in §10 would head off reader questions.
