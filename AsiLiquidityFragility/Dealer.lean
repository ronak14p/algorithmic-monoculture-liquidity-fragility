import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology
namespace Fragility
noncomputable section

variable {p g x y : ℝ}

def enter (p g x : ℝ) := max 0 (1-g*p/(p+x))
def mid (p : ℝ) := (1-p)/2
def cut (p : ℝ) := (1+p)^2/(4*p)
def gap (p g : ℝ) := p*(cut p-g)
def low (p g : ℝ) := mid p - √(gap p g)
def high (p g : ℝ) := mid p + √(gap p g)

theorem quote (V q I L : ℝ) (h : 0 < I+L) :
    V*(q*I+L/2)/(I+L)-V/2 = V*(2*q-1)*I/(2*(I+L)) := by
  field_simp
  ring

theorem frozen (hp : 0 < p) : enter p g 0 = 0 ↔ 1 ≤ g := by
  unfold enter
  rw [add_zero, mul_div_cancel_right₀ _ hp.ne', max_eq_left_iff]
  exact sub_nonpos

theorem liquid (hp : 0 < p) (hx : 0 < x) :
    enter p g x = x ↔ (x-mid p)^2 = gap p g := by
  have h : 0 < p+x := by positivity
  have e : (x-mid p)^2 - gap p g = g*p-(1-x)*(p+x) := by
    unfold mid gap cut
    field_simp
    ring
  unfold enter
  constructor
  · intro t
    rcases max_choice (0 : ℝ) (1-g*p/(p+x)) with z|z
    · linarith
    rw [z] at t
    have a := (div_eq_iff h.ne').mp (show g*p/(p+x)=1-x by linarith)
    linarith
  · intro t
    have a := (div_eq_iff h.ne').mpr (show g*p=(1-x)*(p+x) by linarith)
    rw [a, sub_sub_cancel, max_eq_right hx.le]

theorem roots (hp : 0 < p) (hx : 0 < x) (hg : g ≤ cut p) :
    enter p g x = x ↔ x = low p g ∨ x = high p g := by
  rw [liquid hp hx]
  have h := Real.sq_sqrt (show 0 ≤ gap p g from mul_nonneg hp.le (sub_nonneg.mpr hg))
  unfold low high
  constructor
  · intro e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans h.symm) with t|t
    · right; linarith
    · left; linarith
  · rintro (rfl|rfl) <;> nlinarith

theorem twoBranches (hp : 0 < p) (hs : p < 1) (hg : 1 < g) (hc : g < cut p) :
    0 < low p g ∧ low p g < mid p ∧ mid p < high p g ∧ high p g < 1 ∧
    enter p g (low p g) = low p g ∧ enter p g (high p g) = high p g ∧
    enter p g 0 = 0 := by
  have h : 0 < gap p g := mul_pos hp (sub_pos.mpr hc)
  have a : gap p g = mid p ^ 2 - p*(g-1) := by
    unfold gap cut mid
    field_simp
    ring
  have b : 0 < mid p := by unfold mid; linarith
  have c : √(gap p g) < mid p :=
    (Real.sqrt_lt h.le b.le).mpr (by nlinarith)
  have d := Real.sqrt_pos.mpr h
  have l : 0 < low p g := sub_pos.mpr c
  have r : 0 < high p g := add_pos b d
  refine ⟨l, sub_lt_self _ d, lt_add_of_pos_right _ d, ?_,
    (roots hp l hc.le).mpr (.inl rfl), (roots hp r hc.le).mpr (.inr rfl),
    (frozen hp).mpr hg.le⟩
  unfold high
  unfold mid at *
  linarith

theorem collision (hp : 0 < p) (hs : p < 1) :
    0 < mid p ∧ ∀ x : ℝ, 0 < x → (enter p (cut p) x = x ↔ x = mid p) := by
  refine ⟨by unfold mid; linarith, fun x hx => ?_⟩
  rw [liquid hp hx]
  simp [gap, sub_eq_zero]

theorem freeze (hp : 0 < p) (hc : cut p < g) : enter p g x = x ↔ x = 0 := by
  have h : 1 ≤ cut p := (le_div_iff₀ (by positivity : 0 < 4*p)).mpr
    (by nlinarith [sq_nonneg (p-1)])
  constructor
  · intro t
    have a : 0 ≤ x := t ▸ le_max_left _ _
    rcases a.eq_or_lt with e|e
    · exact e.symm
    have b := (liquid hp e).mp t
    exact False.elim ((mul_neg_of_pos_of_neg hp (sub_neg.mpr hc)).not_ge
      (show 0 ≤ gap p g by rw [← b]; positivity))
  · rintro rfl
    exact (frozen hp).mpr (h.trans hc.le)

theorem stability (hp : 0 < p) (hx : 0 < x) (he : enter p g x = x) :
    g*p/(p+x)^2 = (1-x)/(p+x) ∧
    ((1-x)/(p+x) < 1 ↔ mid p < x) ∧ (1 < (1-x)/(p+x) ↔ x < mid p) := by
  have h : 0 < p+x := by positivity
  unfold enter at he
  rcases max_choice (0 : ℝ) (1-g*p/(p+x)) with a|a
  · linarith
  rw [a] at he
  unfold mid
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1-x = g*p/(p+x) by linarith]
    field_simp
  · rw [div_lt_iff₀ h]; constructor <;> intro t <;> linarith
  · rw [lt_div_iff₀ h]; constructor <;> intro t <;> linarith

theorem rescue {V U q δ z : ℝ} (hv : 0 < V) (hu : 0 < U) :
    V*(2*(q-δ)-1)/(2*U) < z ↔ q-(1/2+U*z/V) < δ := by
  rw [div_lt_iff₀ (by positivity : 0 < 2*U)]
  field_simp
  constructor <;> intro h <;> linarith


theorem uniqueActive (hp : 0 < p) (hg : g < 1) :
    0 < high p g ∧ ∀ x : ℝ, enter p g x = x ↔ x = high p g := by
  have a : gap p g = mid p ^ 2 + p*(1-g) := by
    unfold gap cut mid
    field_simp
    ring
  have b : mid p ^ 2 < gap p g := by nlinarith
  have c : 0 < gap p g := lt_of_le_of_lt (sq_nonneg _) b
  have d := Real.sq_sqrt c.le
  have e := Real.sqrt_pos.mpr c
  have f : 0 < high p g := by unfold high; nlinarith
  have h : g ≤ cut p := by
    unfold gap at c
    by_contra! h
    nlinarith
  refine ⟨f, fun x => ⟨fun t => ?_, ?_⟩⟩
  · have hx : 0 ≤ x := t ▸ le_max_left _ _
    rcases hx.eq_or_lt with z|z
    · subst x; exact False.elim (hg.not_ge ((frozen hp).mp t))
    rcases (roots hp z h).mp t with l|l
    · unfold low at l; nlinarith
    · exact l
  · rintro rfl
    exact (roots hp f h).mpr (.inr rfl)

theorem noBranch (hp : 1 ≤ p) (hg : 1 ≤ g) : enter p g x = x ↔ x = 0 := by
  have h : 0 < p := by linarith
  constructor
  · intro t
    have hx : 0 ≤ x := t ▸ le_max_left _ _
    rcases hx.eq_or_lt with z|z
    · exact z.symm
    have a := (liquid h z).mp t
    unfold mid gap cut at a
    field_simp at a
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) z.le, mul_le_mul_of_nonneg_left hg h.le]
  · rintro rfl
    exact (frozen h).mpr hg

theorem drift (hp : 0 < p) (hx : 0 < x) :
    x < enter p g x ↔ (x-mid p)^2 < gap p g := by
  unfold enter mid gap cut
  rw [lt_max_iff, or_iff_right hx.not_gt]
  field_simp
  constructor <;> intro h <;> linarith

theorem increasing (hp : 0 < p) (hg : 0 ≤ g) (hx : 0 ≤ x) (h : x ≤ y) :
    enter p g x ≤ enter p g y :=
  max_le_max le_rfl (sub_le_sub_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) _)

theorem adjustment (hp : 0 < p) (hg : 0 ≤ g) (f : ℕ → ℝ) (hx : 0 ≤ f 0)
    (hf : ∀ i, f (i+1) = enter p g (f i)) :
    ∃ z, Tendsto f atTop (𝓝 z) ∧ enter p g z = z ∧
      (f 0 ≤ f 1 → f 0 ≤ z) ∧ (f 1 ≤ f 0 → z ≤ f 0) := by
  have hn : ∀ i, 0 ≤ f i := by
    rintro (_|i)
    · exact hx
    · rw [hf]; exact le_max_left _ _
  have up (t : f 0 ≤ f 1) : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    induction i with
    | zero => exact t
    | succ i ih => exact (hf i).trans_le ((increasing hp hg (hn i) ih).trans_eq (hf (i+1)).symm)
  have down (t : f 1 ≤ f 0) : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    induction i with
    | zero => exact t
    | succ i ih => exact (hf (i+1)).trans_le ((increasing hp hg (hn (i+1)) ih).trans_eq (hf i).symm)
  have ex : ∃ z, Tendsto f atTop (𝓝 z) := by
    rcases le_total (f 0) (f 1) with t|t
    · refine ⟨_, tendsto_atTop_ciSup (up t) ⟨max (f 0) 1, ?_⟩⟩
      rintro _ ⟨(_|i), rfl⟩
      · exact le_max_left _ _
      rw [hf]
      have hi := hn i
      exact (max_le (by norm_num : (0 : ℝ) ≤ 1)
        (sub_le_self 1 (by positivity : 0 ≤ g*p/(p+f i)))).trans (le_max_right _ _)
    · exact ⟨_, tendsto_atTop_ciInf (down t) ⟨0, by rintro _ ⟨i,rfl⟩; exact hn i⟩⟩
  obtain ⟨z,hz⟩ := ex
  have h := ge_of_tendsto hz (Eventually.of_forall hn)
  refine ⟨z,hz,?_, fun t => ge_of_tendsto hz
    (.of_forall fun i => up t (Nat.zero_le i)), fun t => le_of_tendsto hz
    (.of_forall fun i => down t (Nat.zero_le i))⟩
  have ht : Tendsto (fun i => enter p g (f i)) atTop (𝓝 (enter p g z)) :=
    tendsto_const_nhds.max (tendsto_const_nhds.sub
      (tendsto_const_nhds.div (tendsto_const_nhds.add hz) (by positivity)))
  exact tendsto_nhds_unique (ht.congr (fun i => (hf i).symm)) ((tendsto_add_atTop_iff_nat 1).mpr hz)

theorem basin (hp : 0 < p) (hs : p < 1) (hg : 1 < g) (hc : g < cut p)
    (f : ℕ → ℝ) (hx : 0 ≤ f 0) (hf : ∀ i, f (i+1) = enter p g (f i)) :
    (f 0 < low p g → Tendsto f atTop (𝓝 0)) ∧
    (low p g < f 0 → Tendsto f atTop (𝓝 (high p g))) := by
  have h : 0 ≤ g := by linarith
  obtain ⟨a,b,c,_,_,e,w⟩ := twoBranches hp hs hg hc
  obtain ⟨z,t,k,u,d⟩ := adjustment hp h f hx hf
  have nz : 0 ≤ z := k ▸ le_max_left _ _
  have sq := Real.sq_sqrt (show 0 ≤ gap p g from mul_nonneg hp.le (sub_nonneg.mpr hc.le))
  constructor
  · intro l
    have j : f 1 ≤ f 0 := by
      rw [hf]
      rcases hx.eq_or_lt with x|x
      · rw [← x,w]
      rw [← not_lt, drift hp x]
      unfold low at l
      nlinarith [Real.sqrt_nonneg (gap p g)]
    rcases nz.eq_or_lt with q|q
    · rwa [q]
    rcases (roots hp q hc.le).mp k with m|m <;> linarith [d j]
  · intro l
    have j : low p g < z := by
      rcases lt_or_ge (f 0) (high p g) with m|m
      · apply l.trans_le
        apply u
        rw [hf]
        apply ((drift hp (a.trans l)).mpr _).le
        unfold low at l
        unfold high at m
        nlinarith
      · have v : ∀ i, high p g ≤ f i := by
          intro i
          induction i with
          | zero => exact m
          | succ i ih =>
            rw [hf]
            exact e.symm.trans_le (increasing hp h (by linarith) ih)
        exact (b.trans c).trans_le (ge_of_tendsto t (.of_forall v))
    rcases (roots hp (a.trans j) hc.le).mp k with m|m
    · exact False.elim (j.ne m.symm)
    · rwa [← m]

theorem unitLoad (hp : 0 < p) (hx : 0 < x) : enter p 1 x = x ↔ x = 1-p := by
  rw [liquid hp hx]
  unfold gap cut mid
  field_simp
  constructor
  · intro h
    apply mul_left_cancel₀ hx.ne'
    linarith
  · intro h
    rw [h]
    ring

theorem multiplier (hp : 0 < p) (hx : 0 < x) (he : enter p g x = x) :
    HasDerivAt (enter p g) ((1-x)/(p+x)) x := by
  have hd : HasDerivAt (fun y => 1-g*p/(p+y)) (g*p/(p+x)^2) x := by
    have t := ((hasDerivAt_const x (g*p)).div ((hasDerivAt_id' x).const_add p)
      (by dsimp; positivity)).const_sub 1
    simpa [Pi.div_def, neg_div] using t
  have h : 0 < 1-g*p/(p+x) := by
    unfold enter at he
    rcases max_choice (0 : ℝ) (1-g*p/(p+x)) with a|a <;> linarith
  rw [← (stability hp hx he).1]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.tendsto.eventually (lt_mem_nhds h)] with y hy
  exact max_eq_right (le_of_lt hy)

theorem foldForm (hp : 0 < p) (hx : 0 ≤ x) (ha : 0 < enter p g x) :
    (p+x)*(enter p g x-x) = p*(cut p-g)-(x-mid p)^2 := by
  unfold enter at *
  rcases max_choice (0 : ℝ) (1-g*p/(p+x)) with h|h
  · linarith
  rw [h]
  unfold cut mid
  field_simp
  ring

theorem jump {L : ℝ} (hp : 0 < p) (hs : p < 1) (hl : 0 < L) :
    0 < L*mid p ∧
    Tendsto (fun y => L*high p y) (𝓝[<] (cut p)) (𝓝 (L*mid p)) ∧
    (∀ y, cut p < y → ∀ z, enter p y z = z → L*z = 0) := by
  have t : Tendsto (fun y : ℝ => y) (𝓝[<] (cut p)) (𝓝 (cut p)) := nhdsWithin_le_nhds
  have h := tendsto_const_nhds (x := L) |>.mul
    (tendsto_const_nhds (x := mid p) |>.add
    (tendsto_const_nhds (x := p) |>.mul (tendsto_const_nhds (x := cut p) |>.sub t)).sqrt)
  refine ⟨mul_pos hl (collision hp hs).1, ?_, fun _ hy _ hz => ?_⟩
  · simpa [high,gap] using h
  · rw [(freeze hp hy).mp hz, mul_zero]
def halfSpread (H p g x : ℝ) := H*(g*p/(p+x))

theorem spreadJump {H : ℝ} (hp : 0 < p) (hs : p < 1) (hh : 0 < H) :
    Tendsto (fun g => halfSpread H p g (high p g)) (𝓝[<] (cut p)) (𝓝 (H*(1-mid p))) ∧
    Tendsto (fun g => halfSpread H p g 0) (𝓝[>] (cut p)) (𝓝 (H*cut p)) ∧
    H*(1-mid p) < H*cut p := by
  have hm := (collision hp hs).1
  have he : cut p*p/(p+mid p) = 1-mid p := by
    have hpm : 0 < p+mid p := by positivity
    field_simp
    unfold mid cut
    field_simp
    ring
  have ht : Tendsto (fun y : ℝ => y) (𝓝[<] (cut p)) (𝓝 (cut p)) := nhdsWithin_le_nhds
  have hx : Tendsto (high p) (𝓝[<] (cut p)) (𝓝 (mid p)) := by
    simpa [Function.comp_def] using (jump hp hs zero_lt_one).2.1
  refine ⟨?_, ?_, mul_lt_mul_of_pos_left ?_ hh⟩
  · rw [← he]
    exact tendsto_const_nhds.mul ((ht.mul tendsto_const_nhds).div
      (tendsto_const_nhds.add hx) (by positivity))
  · have ht' : Tendsto (fun y : ℝ => y) (𝓝[>] (cut p)) (𝓝 (cut p)) := nhdsWithin_le_nhds
    simpa [halfSpread, mul_div_cancel_right₀ _ hp.ne'] using ht'.const_mul H
  · have h1 : 1 ≤ cut p := by
      unfold cut
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1-p)]
    linarith

end
end Fragility
