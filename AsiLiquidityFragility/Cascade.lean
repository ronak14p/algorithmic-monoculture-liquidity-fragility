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

variable {N : ℕ} {r a l E s z d : ℝ}
-- In gain, radius, caps and separation, a is raw impact α.
-- In step, wave, bound, network, synchronized and robust, a is α(ℓ−1).
-- In the scalar geometric series (finiteLoss, survival, wipeout), a is G.
def mode (N : ℕ) (r : ℝ) := 1+((N : ℝ)-1)*r
def step (r a : ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  a*((1-r)*x i+r*∑ j, x j)
def gain (N : ℕ) (r a l : ℝ) := a*(l-1)*mode N r

theorem common (r a z : ℝ) (i : Fin N) :
    step r a (fun _ => z) i = a*mode N r*z := by
  simp [step, mode]
  ring

theorem contrast (r a : ℝ) (x : Fin N → ℝ) (h : ∑ j, x j = 0) (i : Fin N) :
    step r a x i = a*(1-r)*x i := by
  simp [step, h, mul_assoc]

theorem bound (hr : 0 ≤ r) (hu : r ≤ 1) (ha : 0 ≤ a)
    (x : Fin N → ℝ) (h : ∀ i, |x i| ≤ z) (i : Fin N) :
    |step r a x i| ≤ a*mode N r*z := by
  have b : |∑ j, x j| ≤ N*z := by
    calc
      _ ≤ ∑ j, |x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, z := Finset.sum_le_sum fun j _ => h j
      _ = _ := by simp
  unfold step
  rw [abs_mul, abs_of_nonneg ha, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr hu)]
  unfold mode
  linarith only [mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left b hr]

theorem radius (hm : 0 < mode N r) (hl : 1 < l) :
    gain N r a l < 1 ↔ a < (1/(l-1))*(1/mode N r) := by
  unfold gain
  have h := sub_pos.mpr hl
  field_simp

theorem caps (hm : 0 < mode N r) (hn : 1 < (N : ℝ)) (ha : 0 < a) (hl : 1 < l) :
    (gain N r a l < z ↔ l < 1+z/(a*mode N r)) ∧
    (gain N r a l < z ↔ r < (z/(a*(l-1))-1)/((N : ℝ)-1)) := by
  have h := sub_pos.mpr hl
  have k := sub_pos.mpr hn
  unfold gain
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
    ring_nf
  · rw [lt_div_iff₀ k, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    unfold mode
    ring_nf

theorem finiteLoss (ha : 0 ≤ a) (hb : a < 1) (s : ℝ) :
    HasSum (fun t : ℕ => s*a^t) (s/(1-a)) := by
  simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one ha hb).mul_left s

theorem survival (he : 0 < E) (hb : a < 1) :
    0 < E-s/(1-a) ↔ a < 1-s/E := by
  rw [sub_pos, div_lt_iff₀ (sub_pos.mpr hb), lt_sub_comm, div_lt_iff₀ he]
  ring_nf

theorem wipeout (ha : 1 ≤ a) (hs : 0 < s) (E : ℝ) :
    ∃ k : ℕ, E ≤ ∑ t ∈ Finset.range k, s*a^t := by
  obtain ⟨k,h⟩ := exists_nat_gt (E/s)
  refine ⟨k, le_trans ((div_lt_iff₀ hs).mp h).le ?_⟩
  calc
    _ = ∑ _t ∈ Finset.range k, s := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ => le_mul_of_one_le_right hs.le (one_le_pow₀ ha)

theorem separation (he : 0 < E) (hs : 0 < s)
    (hi : a*(l-1) < 1-s/E) (hc : 1 ≤ gain N r a l) :
    gain N 0 a l < 1 ∧ 0 < E-s/(1-gain N 0 a l) ∧
    ∃ k : ℕ, E ≤ ∑ t ∈ Finset.range k, s*(gain N r a l)^t := by
  have h : gain N 0 a l < 1-s/E := by simpa [gain,mode] using hi
  have b := h.trans (sub_lt_self _ (div_pos hs he))
  exact ⟨b,(survival he b).mpr h, wipeout hc hs E⟩


def wave (r a : ℝ) (x : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x
  | t+1 => step r a (wave r a x t)

theorem synchronized (r a s : ℝ) (t : ℕ) (i : Fin N) :
    wave r a (fun _ => s) t i = s*(a*mode N r)^t := by
  induction t generalizing i with
  | zero => simp [wave]
  | succ t ih =>
    rw [wave, show wave r a (fun _ : Fin N => s) t =
      fun _ => s*(a*mode N r)^t from funext ih, common, pow_succ]
    ring

theorem simultaneous (hg : 0 ≤ a*mode N r) (hc : a*mode N r < 1) (s : ℝ) :
    ∀ i : Fin N, HasSum (fun t => wave r a (fun _ => s) t i) (s/(1-a*mode N r)) := by
  intro i
  simp_rw [synchronized]
  exact finiteLoss hg hc s

theorem divergence (hg : 1 ≤ a*mode N r) (hs : 0 < s) (i : Fin N) :
    ¬ Summable (fun t => wave r a (fun _ => s) t i) := by
  simp_rw [synchronized]
  intro h
  obtain ⟨m,hm⟩ := wipeout hg hs ((∑' t : ℕ, s*(a*mode N r)^t) + 1)
  have h₀ : 0 ≤ a*mode N r := zero_le_one.trans hg
  have hb := h.sum_le_tsum (Finset.range m) (fun t _ => by positivity)
  linarith

theorem network (hr : 0 ≤ r) (hu : r ≤ 1) (ha : 0 ≤ a)
    (hg : 0 ≤ a*mode N r) (hc : a*mode N r < 1)
    (x : Fin N → ℝ) (hx : ∀ i, |x i| ≤ s) (i : Fin N) :
    Summable (fun t => wave r a x t i) ∧
    (∑' t, wave r a x t i) ≤ s/(1-a*mode N r) := by
  have h : ∀ t : ℕ, ∀ j, |wave r a x t j| ≤ s*(a*mode N r)^t := by
    intro t
    induction t with
    | zero => simpa [wave] using hx
    | succ t ih =>
      intro j
      rw [wave, pow_succ]
      exact (bound hr hu ha _ ih j).trans (le_of_eq (by ring))
  have g := finiteLoss hg hc s
  have b : Summable (fun t => wave r a x t i) :=
    .of_norm_bounded g.summable (fun t => by rw [Real.norm_eq_abs]; exact h t i)
  exact ⟨b, (b.tsum_le_tsum (fun t => (le_abs_self _).trans (h t i))
    g.summable).trans_eq g.tsum_eq⟩

theorem robust (i : Fin N) (he : 0 < E) (hs : 0 < s) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 ≤ a) (hg : 0 ≤ a*mode N r) :
    (∀ x : Fin N → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ s) →
      Summable (fun t => wave r a x t i) ∧ 0 < E - ∑' t, wave r a x t i) ↔
      a*mode N r < 1-s/E := by
  constructor
  · intro h
    obtain ⟨b,k⟩ := h (fun _ => s) (fun _ => ⟨hs.le,le_rfl⟩)
    simp_rw [synchronized] at b k
    have hc : a*mode N r < 1 := by
      by_contra! hn
      obtain ⟨m,hm⟩ := wipeout hn hs E
      have w := b.sum_le_tsum (Finset.range m) (fun t _ => by positivity)
      exact (sub_pos.mp k).not_ge (hm.trans w)
    rw [(finiteLoss hg hc s).tsum_eq] at k
    exact (survival he hc).mp k
  · intro h x hx
    have hc := h.trans (sub_lt_self _ (div_pos hs he))
    obtain ⟨b,k⟩ := network hr hu ha hg hc x
      (fun j => by rw [abs_of_nonneg (hx j).1]; exact (hx j).2) i
    exact ⟨b, sub_pos.mpr (k.trans_lt (sub_pos.mp ((survival he hc).mpr h)))⟩
end
end Fragility
