import AsiLiquidityFragility.Auction
import AsiLiquidityFragility.Dealer
import AsiLiquidityFragility.Cascade

open Filter Topology
namespace Fragility

theorem auctionWitness :
    Market 2 1 2 (row 2 1 1 (1/2)) 2 1 (2/11) ∧
    residual 2 1 (1/2) (5/2) = 7/11 ∧
    2*1*((1 : ℝ)-(2/11)*1*(7/2)) = 8/11 := by
  norm_num [row, residual]
  rw [auction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [beta, impact]; norm_num [h]

theorem replicatedWitness :
    Market 8 1 2 (row 8 1 1 1) 2 (1/2) (1/9) ∧
    residual 8 1 1 2 = 5/9 ∧
    8*(1/2)*((1 : ℝ)-(1/9)*(1/2)*16) = 4/9 := by
  norm_num [row, residual]
  rw [auction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [beta, impact]; norm_num [h]

theorem pairIndependent :
    Market 2 1 2 (row 2 1 1 0) 2 1 (1/5) ∧
    residual 2 1 0 3 = 3/5 ∧
    2*1*((1 : ℝ)-(1/5)*1*3) = 4/5 := by
  norm_num [row, residual]
  rw [auction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [beta, impact]; norm_num [h]

theorem pairCommon :
    Market 2 1 2 (row 2 1 1 1) 2 1 (1/6) ∧
    residual 2 1 1 2 = 2/3 ∧
    2*1*((1 : ℝ)-(1/6)*1*4) = 2/3 := by
  norm_num [row, residual]
  rw [auction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [beta, impact]; norm_num [h]

theorem eightIndependent :
    Market 8 1 2 (row 8 1 1 0) 2 (1/2) (2/11) ∧
    residual 8 1 0 3 = 3/11 ∧
    8*(1/2)*((1 : ℝ)-(2/11)*(1/2)*9) = 8/11 := by
  norm_num [row, residual]
  rw [auction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [beta, impact]; norm_num [h]

theorem eightMixed :
    Market 8 1 2 (row 8 1 1 (1/2)) 2 (1/2) (4/29) ∧
    residual 8 1 (1/2) (5/2) = 13/29 ∧
    8*(1/2)*((1 : ℝ)-(4/29)*(1/2)*(25/2)) = 16/29 := by
  norm_num [row, residual]
  rw [auction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [beta, impact]; norm_num [h]

theorem dealerWitness :
    enter (1/4) (3/2) (1/4) = 1/4 ∧ enter (1/4) (3/2) (1/2) = 1/2 ∧
    cut (1/4) = 25/16 ∧ mid (1/4) = 3/8 ∧
    (∀ x, enter (1/4) 2 x = x ↔ x = 0) := by
  refine ⟨?_,?_,?_,?_,fun _ => freeze (by norm_num) (by norm_num [cut])⟩ <;>
    norm_num [enter,cut,mid,max_def]

theorem lossWitness :
    gain 3 0 (1/4) 3 = 1/2 ∧ gain 3 1 (1/4) 3 = 3/2 ∧
    0 < 1-(1/4)/(1-gain 3 0 (1/4) 3) ∧
    (1 : ℝ) ≤ ∑ t ∈ Finset.range 3, (1/4)*(gain 3 1 (1/4) 3)^t := by
  norm_num [gain,mode,Finset.sum_range_succ]

-- Concrete specializations also exercise the non-algebraic conclusions.
example := accounting 2 1 1 (1/2)
example := bridge 2 1 1 (1/2)
example := strictResponse (d := 2) (p := 2/11) (x := 1) (b := 7/2) (v := 1)
  (by norm_num) (by norm_num) (by norm_num) 1 0 (by norm_num)
example := responseFOC (by norm_num) auctionWitness.1.1 auctionWitness.1.2.1
example := outcomes (n := 2) (d := 2) (b := 7/2) (u := 2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
example := diverse (v := 1) (by norm_num) 1
example := monoculture (v := 1) (r := 1/2) (t := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := depth (v := 1) (d := 2) (u := 2) (a := 0)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3
example := cluster 2 3 1 1
example := clusterLimit (v := 1) (m := 2) (t := 1) (by norm_num) (by norm_num) (by norm_num)
example := precision (n := 2) (v := 1) (u := 2) (by norm_num) (by norm_num) (by norm_num) (1/2)
example := quote 4 (7/8) 1 2 (by norm_num)
example := twoBranches (p := 1/4) (g := 3/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num [cut])
example := collision (p := 1/4) (by norm_num) (by norm_num)
example := stability (by norm_num) (by norm_num) dealerWitness.1
example := stability (by norm_num) (by norm_num) dealerWitness.2.1
example := adjustment (p := 1/4) (g := 3/2) (by norm_num) (by norm_num)
  (fun _ => 1/2) (by norm_num) (fun _ => dealerWitness.2.1.symm)
example := uniqueActive (p := 1/4) (g := 1/2) (by norm_num) (by norm_num)
example := noBranch (p := 2) (g := 2) (x := 1/2) (by norm_num) (by norm_num)
example := drift (p := 1/4) (g := 3/2) (x := 3/8) (by norm_num) (by norm_num)
example := rescue (V := 4) (U := 1) (q := 1) (δ := 1/8) (z := 25/16)
  (by norm_num) (by norm_num)
example := common 1 (1/2) (1/4) (0 : Fin 3)
example := contrast (1/2) (1/2) (fun i : Fin 2 => if i = 0 then 1 else -1)
  (by norm_num [Fin.sum_univ_succ]) 0
example := radius (N := 3) (r := 1) (a := 1/4) (l := 3) (by norm_num [mode]) (by norm_num)
example := caps (N := 3) (r := 1) (a := 1/4) (l := 3) (z := 3/4)
  (by norm_num [mode]) (by norm_num) (by norm_num) (by norm_num)
example := synchronized 1 (1/2) (1/4) 2 (0 : Fin 3)
example := network (r := 0) (a := 1/2) (s := 1/4)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num [mode]) (by norm_num [mode])
  (fun _ : Fin 3 => 1/4) (by intro i; norm_num) 0
example := separation (E := 1) (s := 1/4) (a := 1/4) (l := 3) (N := 3) (r := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num [gain,mode])
example := basin (p := 1/4) (g := 3/2) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num [cut]) (fun _ => 1/2) (by norm_num) (fun _ => dealerWitness.2.1.symm)
example := unitLoad (p := 1/4) (x := 3/4) (by norm_num) (by norm_num)
example := multiplier (by norm_num) (by norm_num) dealerWitness.2.1
example := robust (0 : Fin 3) (E := 1) (s := 1/4) (r := 0) (a := 1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [mode])
example := equilibrium (n := 2) (v := 1) (t := 1) (r := 1/2) (u := 2) (x := 1) (p := 2/11)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := profitLimit (n := 2) (v := 1) (u := 2) (by norm_num) (by norm_num) (by norm_num) (1/2)
example := foldForm (p := 1/4) (g := 3/2) (x := 1/2) (by norm_num) (by norm_num)
  (by rw [dealerWitness.2.1]; norm_num)
example := jump (p := 1/4) (L := 4) (by norm_num) (by norm_num) (by norm_num)
end Fragility
