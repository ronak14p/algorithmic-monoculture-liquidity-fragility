Verdict: APPROVE
Blockers: 0

# Referee Report R2: Diff-Check and Sign-Off (Mathematics and Lean 4.33.1)

**Paper:** *Algorithmic Monoculture in Financial Markets: Price Discovery, Liquidity Freezes, and Fire Sales* (Superintelligence and the Global Economy III).
**Round:** R2. This round checks the author's response to every R1 finding in `REFEREE_REVIEW_R1.md` and re-runs every release gate from a clean shell.
**Files examined:** `manuscript.tex`, `Manuscript.pdf`, `AsiLiquidityFragility.lean`, `AsiLiquidityFragility/{Auction,Dealer,Cascade}.lean`, `audit.py`, `README.md`, `zenodo-metadata.json`, `lean_check.log`, `primary.log`, `SHA256SUMS.txt`.
**Write policy:** I edited no shipped file. All re-run outputs went to `/tmp` (`/tmp/r2_*`). The Python gates ran in a fresh isolated venv (`/tmp/r2_venv`, Python 3.12.13, SymPy 1.14.0, NumPy 2.5.5), using the versions the README pins.

---

## Summary

Every R1 item is resolved, and I found no regressions.

- **Lean:** the four new theorems (`impactDecreases`, `simultaneous`, `divergence`, `spreadJump`) and the five new auction-table witnesses are sound and non-vacuous. Each states exactly what the manuscript claims for it. All 59 declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- **Bibliography:** the six new entries are accurate.
- **Gates:** every release gate passes.

The remaining notes at the end are optional polish.

---

## R1 Items: Item-by-Item Resolution

| R1 item | R1 finding (short) | What changed | Evidence checked | Status |
|---|---|---|---|---|
| **P1-1** | Closest prior art missing (GLT/CFS/DE for the cascade, Dow/AP for the dealer, FV/BCW for the auction); novelty framing relied on the gap | §2 is rewritten. (1) The auction is the "one-shot correlated-signal special case" of FV, and BCW is cited for continuous-time competition. (2) The text states that "Dow already shows" the spread → informed-share → spread loop; AP is cited. The claimed contribution is narrowed to the complete classification and basins of the clipped map and fold hysteresis. (3) The cascade "specialize[s] the leverage-targeting fire-sale framework of Greenwood, Landier and Thesmar"; CFS and DE are cited. The claimed novelty is narrowed to the sharp `G<1−s/E` condition, the single attaining seed, and the machine-checked proofs. | `manuscript.tex` l.39–46; PDF p.1–2; bibliography l.299–335 | ✅ Resolved |
| **P2-1(a)** | Thm 8 "exactly when G<1": necessity had no named Lean theorem | New `divergence`: `1 ≤ a*mode N r → 0 < s → ¬ Summable (wave r a (fun _ => s) · i)`. With `network` (sufficiency), both directions are now formal. Row 8 of the map lists `simultaneous`, `divergence`, `wipeout`. | `Cascade.lean` (`divergence`); map row 8; README | ✅ Resolved |
| **P2-1(b)** | Thm 7 infima rely on lemmas not listed in row 7 | Row 7 now lists `collision`, `freeze`, `stability`, `multiplier`, `frozen`, `unitLoad`, and says "The text combines these to identify both infima." The proof of Thm 7 spells out the assembly. | map row 7; `manuscript.tex` l.165–169 | ✅ Resolved |
| **P2-2(i)** | ∂λ*/∂ρ<0 claimed but not formalized | New `impactDecreases`: for `1<n`, `0<v,t,u`, `0≤r₁<r₂`, the strict decrease λ*(r₂) < λ*(r₁) holds, stated on `impact n v (v+t) (row n v t r) u`, which is exactly λ* = F√(nD)/(UA). The Thm 1 proof adds the matching text, including "for n=1 neither changes". | `Auction.lean`; map row 1; manuscript l.83 | ✅ Resolved |
| **P2-2(ii)** | Fold dynamics (attracting from above, decay below b) read as covered by Lean | Now headed "*Fold dynamics (text proof)*", with a complete argument. The map row 6 and the Boundary paragraph both say "one-sided dynamics at the fold are text only". I re-derived the argument and it is correct. At g=C, foldForm gives (p+x)(T−x) = −(x−b)² ≤ 0 where entry is positive, and T=0<x where entry is clipped. T(b)=b and monotonicity keep states above b at or above b, so their limit is b. States below b have a fixed limit below b, which must be 0. | manuscript l.157, l.273, l.285 | ✅ Resolved (disclosed as text) |
| **P2-2(iii)** | Half-spread jump H(1−b) → HC not formalized | New `spreadJump` with `halfSpread H p g x := H*(g*p/(p+x))`. It proves the left limit along the high branch, H(1−b); the right limit at zero mass, HC; and strict ordering. `halfSpread` matches the text's h(L₀x) = Hgp/(p+x), which I confirmed from h(L) = V(2q−1)I/(2(I+L)) with Γ = V(2q−1)/(2H) and Ψ = p. | `Dealer.lean`; manuscript l.157; map row 6 | ✅ Resolved |
| **P2-2(iv)** | "Attained simultaneously" not stated in Lean | New `simultaneous`: `∀ i, HasSum (wave r a (s·𝟙) · i) (s/(1−G))` for `0 ≤ G < 1`. | `Cascade.lean`; map row 8 | ✅ Resolved |
| **P2-3** | Notation collisions; Lean `a` convention undocumented | Common-error variance → κ; gross shocks → Δᵢ; identity → Id_N; first-loss buffer → R; signal/order → w/y; cascade coefficient → ξ = α(ℓ−1). Each of D, I, b, a, c, s now has one meaning in the paper. The Lean `a` convention appears in a dedicated map row and in comments at the top of `Cascade.lean`. The `payoff` `s`/`z` ↔ w/y mapping is in the Boundary paragraph. | manuscript l.55–57, 121, 173–176, 278, 285; `Cascade.lean` l.14–16 | ✅ Resolved |
| **P2-4** | Non-row-normalized W disclosed only once | The disclosure now appears in three places: (1) the abstract ("W is not row-normalized … Normalizing each row would make the convergence threshold independent of overlap"); (2) the Thm 8 statement ("For the unnormalized matrix W (fixed diagonal, increasing total exposure)"); (3) the paragraph after Thm 8, which explains the 1/N effect and says that W/M gives the r-independent boundary 1/(ℓ−1). I checked that with W/M both the common eigenvalue and the max row sum are 1, so G = ξ. | manuscript l.30, 181, 191 | ✅ Resolved |
| **M1** | Concavity qualifier unnecessary | Thm 1 now claims "the unique symmetric linear equilibrium". The proof excludes λ<0 (positive quadratic term) and λ=0 (positive linear slope) at w=1. The Boundary paragraph notes that Lean's `Market` assumes 0<λ. | manuscript l.65, 79, 285 | ✅ Resolved |
| **M2** | `bridge` listed under Result 1 | Moved to row 2. | map row 2 | ✅ Resolved |
| **M3** | `\newpage` per section | Removed: no `\newpage` remains, and the PDF went from 11 to 9 pages. | `grep newpage` empty; `pdfinfo` | ✅ Resolved |
| **M4** | `audit.py` missed `lemma`/`instance`/`macro`/`notation` | The forbidden-token regex now includes `instance`, `macro`, `notation`, `extern`, `elab`, `attribute`, `local`, `decreasing_by`, `termination_by`, `private`, `protected`, `@[`. The declaration regex matches `theorem|lemma`, with a count cross-check. | `audit.py` | ✅ Resolved |
| **M5** | Only one auction-table row witnessed | All six rows are witnessed in R: `pairIndependent`, `auctionWitness`, `pairCommon`, `eightIndependent`, `eightMixed`, `replicatedWitness`. Each proves `Market … λ`, the residual V_n and the profit Π_n. I re-checked each value against the table by hand; for example, (8, ½) gives row = 25/2, λ = 4/29, V = 13/29, Π = 16/29. | `AsiLiquidityFragility.lean`; table l.227–233 | ✅ Resolved |
| **M6** | Zenodo metadata lacked version/date | `"version": "1.0.0"` and `"publication_date": "2026-12-17"` added. The CC BY 4.0 / MIT split is stated in the description. | `zenodo-metadata.json` | ✅ Resolved |
| **M7** | Referee files not in manifest | `verify_independent.py`, `independent.log` and `REFEREE_REVIEW_R1.md` are now listed. Coverage against `find … -prune .lake` is exact; only the manifest itself is excluded, by design. | `SHA256SUMS.txt` (20 entries) | ✅ Resolved |
| **M8** | Lean statements broader than paper | §10 now states that `auction` accepts real n, `equilibrium` needs no upper bound on ρ, and `robust` does not require s<E. | manuscript l.287 | ✅ Resolved |

---

## New Lean Proofs: Soundness, Fidelity, Non-Vacuity

| Declaration | Statement (paraphrase) | Soundness | Fidelity to manuscript | Non-vacuity (my `/tmp/r2_witness.lean`, exit 0) |
|---|---|---|---|---|
| `impactDecreases` (A) | 1<n, 0<v,t,u, 0≤r₁<r₂ ⇒ λ*(r₂)<λ*(r₁) | Strict growth of `row` in r, because (n−1)t>0. Then `div_lt_div_of_pos_left` on the positive numerator. No hidden assumptions. | Matches the abstract "with multiple traders … reduces price impact" and the Thm 1 proof (n≥2; n=1 constant) | n=2, F=t=1, U=2, ρ: 0→1 gives λ* 1/5 > 1/6 ✅ |
| `simultaneous` (C) | 0≤G<1 ⇒ ∀ i, HasSum (common-seed waves at i) (s/(1−G)) | Rewrites with `synchronized`, then applies `finiteLoss` | "attained simultaneously for d⁰ = s𝟙" (Thm 8) | N=3, r=0, ξ=½, s=¼ (paper example, G=½) ✅ |
| `divergence` (C) | 1≤G, 0<s ⇒ ¬Summable (common-seed waves at i) | Assumes summability. `wipeout` gives a finite partial sum ≥ tsum+1, and `sum_le_tsum` with nonnegative terms gives a contradiction. Correct. | Necessity half of "converge … exactly when G<1" (Thm 8 proof: "every common wave is at least the seed") | r=1 (G=3/2) and the boundary r=½ (G=1) from the cascade table ✅ |
| `spreadJump` (D) | 0<p<1, 0<H ⇒ halfSpread along the high branch → H(1−b) as g↑C; halfSpread at 0 → HC as g↓C; H(1−b) < HC | Uses the identity C·p/(p+b) = 1−b and the limit high→b from `jump` (applied with L=1), and C≥1>1−b because b>0. Correct. | Text: "tends to H(1−b) from the active side … right limit HC > H(1−b)" | p=¼, H=1: limits 5/8 and 25/16. Active-branch identity `halfSpread 1 ¼ (3/2) ½ = 1·(1−½)` ✅ |
| Six auction-row witnesses (R) | `Market n 1 2 (row n 1 1 ρ) 2 β λ` ∧ residual ∧ profit for each table row | Each goes through the `auction` characterization plus exact √4 = 2 and √16 = 4 rewrites | All 6 rows of the auction table, exactly | They are themselves concrete instances ✅ |

**Axioms.** All four new theorems and all six witnesses depend only on `[propext, Classical.choice, Quot.sound]`. The new code has no `sorry`, `native_decide`, `set_option` or attributes.

---

## New Bibliography Entries

| Entry in `manuscript.tex` | Check | Usage in text |
|---|---|---|
| Cifuentes, Ferrucci, Shin (2005), "Liquidity risk and contagion", *JEEA* 3(2–3), 556–566 | ✅ authors, year, title, journal, vol/issue, pages | "contagion through asset prices": accurate |
| Greenwood, Landier, Thesmar (2015), "Vulnerable banks", *JFE* 115(3), 471–485 | ✅ | "leverage-targeting fire-sale framework": accurate source of the operator |
| Duarte, Eisenbach (2021), "Fire-sale spillovers and systemic risk", *JF* 76(3), 1251–1294 | ✅ | "measure fire-sale spillovers": accurate |
| Dow (2004), "Is liquidity self-fulfilling?", *Journal of Business* 77(4), 895–908 | ✅ | Self-fulfilling spread/participation loop credited explicitly: accurate |
| Back, Cao, Willard (2000), "Imperfect competition among informed traders", *JF* 55(5), 2117–2155 | ✅ | "related competition in continuous time": accurate |
| Admati, Pfleiderer (1988), "A theory of intraday patterns: Volume and price variability", *RFS* 1(1), 3–40 | ✅ | "discretionary timing": accurate |

The ten R1-era entries are unchanged and remain correct. All 16 `\cite` keys resolve, and the PDF contains no `[?]`.

---

## Release Gates (re-run from a clean shell, R2)

| Gate | Command / method | Result |
|---|---|---|
| Build | `source env.sh && nice -n 15 lake build --offline` | `Build completed successfully (1993 jobs).` exit 0; 0 errors, 0 warnings ✅ |
| Fresh per-file compile | `lake env lean` on `AsiLiquidityFragility.lean`, `Auction.lean`, `Dealer.lean`, `Cascade.lean` | all exit 0 with empty output ✅ |
| Forbidden tokens | whole-word grep for `sorry admit axiom native_decide unsafe implemented_by partial opaque set_option instance macro notation elab attribute private protected extern`, plus `@[` | no matches ✅ |
| Declaration count | `^(theorem\|lemma) ` | 8 (R) + 17 (A) + 20 (D) + 14 (C) = **59** ✅ |
| Axiom audit | my own `/tmp/r2_axioms.lean` with `#print axioms` for all 59 names | 59/59 `[propext, Classical.choice, Quot.sound]`; set-identical to `lean_check.log` ✅ |
| New-theorem witnesses | `/tmp/r2_witness.lean` (7 instances, above) | exit 0 ✅ |
| Author's Python | `python -I verify_primary.py > /tmp/r2_primary.log` | `PASS 1662 checks`; byte-identical to `primary.log` ✅ |
| Independent Python | `python -I verify_independent.py > /tmp/r2_independent.log` (~27 s) | `PASS 54759 independent checks`; byte-identical to `independent.log` ✅ |
| PDF integrity | `pdftotext Manuscript.pdf -` | 9 pages; 0 occurrences of `??`; no undefined references or citations ✅ |
| PDF ↔ source | `tectonic manuscript.tex` in `/tmp/r2_tex`, then diff the `pdftotext` outputs | text identical; no LaTeX warnings (only host fontconfig notices) ✅ |
| Leak scan | PDF text, PDF strings and all shipped text files: internal decision/issue codes, home paths, user names, Tailscale ranges, host nicknames, AI model or vendor names | none ✅ |
| Checksums | `sha256sum -c SHA256SUMS.txt` | **20/20 OK** ✅ |
| Manifest coverage | `find . -path ./.lake -prune -o -type f` vs manifest | exact; only `SHA256SUMS.txt` itself is excluded, by design ✅ |

---

## Optional Polish (non-blocking; does not affect the verdict)

1. **Manifest after sign-off.** This file, `REFEREE_REVIEW_R2.md`, is new and is not in `SHA256SUMS.txt`. Regenerate the manifest with the README command before archiving if the R2 report should ship. Otherwise the 20 listed files verify as they are.
2. **Root-module coverage.** `impactDecreases`, `simultaneous`, `divergence` and `spreadJump` are not exercised in `AsiLiquidityFragility.lean`. My `/tmp` witnesses show they are non-vacuous, and adding similar `example`s would make the root module self-documenting.
3. **Letter R.** "R" is the first-loss buffer in §7 and the root-module label in §10. Context makes each clear, but a different module label (for example "Root") would remove the last overlap.
4. **README wording.** The README says the referee's script "uses the original variable names" (w was s and so on). That is accurate. One extra clause mapping the old symbols (s→w, z→y, b→κ, D_i→Δᵢ) to the new ones would help readers of `verify_independent.py`.

---

## Sign-Off

Every R1 item (P1-1, P2-1, P2-2, P2-3, P2-4, M1–M8) is resolved. The new Lean results are sound, non-vacuous, faithful to the manuscript, and use only standard axioms. The bibliography additions are accurate. All release gates pass on a clean re-run. I approve this version for release.
