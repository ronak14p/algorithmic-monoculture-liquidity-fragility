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

variable {n v d b u x p : ℝ}

def row (n v t r : ℝ) := n*v + (1+(n-1)*r)*t
def denom (n v t r : ℝ) := (n+1)*v + (2+(n-1)*r)*t
def beta (n d u : ℝ) := u / √(n*d)
def impact (n v d b u : ℝ) := v * √(n*d) / (u*(b+d))
def payoff (v d b x p s z : ℝ) := z * ((v-p*x*(b-d))*s-p*d*z)
def Market (n v d b u x p : ℝ) : Prop :=
  0 < p ∧ (∀ s z, payoff v d b x p s z ≤ payoff v d b x p s (x*s)) ∧
  p = n*x*v / (n*x^2*b+u^2)

theorem accounting (n v t r : ℝ) :
    denom n v t r - row n v t r = v+t ∧
    row n v t r = v+t+(n-1)*(v+r*t) := by
  unfold denom row
  constructor <;> ring

lemma impactDecreases {t r₁ r₂ : ℝ} (hn : 1 < n) (hv : 0 < v)
    (ht : 0 < t) (hu : 0 < u) (hr : 0 ≤ r₁) (h : r₁ < r₂) :
    impact n v (v+t) (row n v t r₂) u < impact n v (v+t) (row n v t r₁) u := by
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hd := sub_pos.mpr hn
  have he : row n v t r₁ < row n v t r₂ := by
    unfold row
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (add_lt_add_right (mul_lt_mul_of_pos_left h hd) _) ht) _
  unfold impact
  exact div_lt_div_of_pos_left (by positivity) (by unfold row; positivity)
    (mul_lt_mul_of_pos_left (add_lt_add_left he _) hu)

theorem strictResponse (hd : 0 < d) (hp : 0 < p) (f : p*x*(b+d)=v)
    (s z : ℝ) (hz : z ≠ x*s) :
    payoff v d b x p s z < payoff v d b x p s (x*s) := by
  rw [← f]
  unfold payoff
  have h := mul_pos (mul_pos hp hd) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
  linarith only [h]

theorem responseFOC (hd : 0 < d) (hp : 0 < p)
    (h : ∀ s z, payoff v d b x p s z ≤ payoff v d b x p s (x*s)) :
    p*x*(b+d)=v := by
  let a := v-p*x*(b+d)
  let z := x+a/(2*p*d)
  have e : (payoff v d b x p 1 z - payoff v d b x p 1 (x*1))*(4*p*d) = a^2 := by
    unfold payoff z a
    field_simp
    ring
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h 1 z))
    (show 0 ≤ 4*p*d by positivity)
  rw [e] at hh
  exact (sub_eq_zero.mp (show v-p*x*(b+d)=0 from
    sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg a)))).symm

theorem auction (hn : 0 < n) (hv : 0 < v) (hd : 0 < d) (hb : 0 < b) (hu : 0 < u) :
    Market n v d b u x p ↔ x = beta n d u ∧ p = impact n v d b u := by
  have hs : 0 < √(n*d) := by positivity
  have he := Real.sq_sqrt (show 0 ≤ n*d by positivity)
  have ha : 0 < b+d := by positivity
  constructor
  · rintro ⟨hp,ho,hr⟩
    have f := responseFOC hd hp ho
    have hx : 0 < x := by
      by_contra! h
      exact hv.not_ge (f ▸ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hp.le h) ha.le)
    have g := (eq_div_iff (show n*x^2*b+u^2 ≠ 0 by positivity)).mp hr
    have eq : (x*√(n*d))^2 = u^2 := by
      rw [mul_pow, he]
      apply mul_left_cancel₀ hp.ne'
      linear_combination n*x*f - g
    have ex : x*√(n*d)=u := by
      simpa [Real.sqrt_sq (show 0 ≤ x*√(n*d) by positivity), Real.sqrt_sq hu.le]
        using congrArg Real.sqrt eq
    refine ⟨(eq_div_iff hs.ne').mpr ex, (eq_div_iff (by positivity : u*(b+d) ≠ 0)).mpr ?_⟩
    rw [← ex, ← f]
    ring
  · rintro ⟨rfl,rfl⟩
    have hp : 0 < impact n v d b u := by unfold impact; positivity
    refine ⟨hp, ?_, ?_⟩
    · intro s z
      by_cases h : z = beta n d u*s
      · exact le_of_eq (congrArg _ h)
      apply (strictResponse hd hp _ s z h).le
      unfold impact beta
      field_simp
    · unfold impact beta
      field_simp
      nlinarith only [congrArg (fun y => y*u^2) he, he]

theorem outcomes (hn : 0 < n) (hd : 0 < d) (hb : 0 < b) (hu : 0 < u) (v : ℝ) :
    let x := beta n d u
    let p := impact n v d b u
    v-p*n*x*v = v*(b+d-n*v)/(b+d) ∧
    n*x*(v-p*x*b) = v*u*√(n*d)/(b+d) := by
  unfold beta impact
  have h := Real.sq_sqrt (show 0 ≤ n*d by positivity)
  dsimp
  constructor
  · field_simp
  · field_simp
    rw [h]; ring

def residual (n v a c : ℝ) := v*(n*a+c)/(n*(v+a)+c)

theorem floorGap (hn : 0 < n) (hv : 0 < v) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    v*a/(v+a) < residual n v a c := by
  unfold residual
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < v^2*c by positivity]

theorem discovery (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Tendsto (fun i : ℕ => residual i v a c) atTop (𝓝 (v*a/(v+a))) := by
  have hi : Tendsto (fun i : ℕ => (i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x := c) |>.mul hi
  have t := (tendsto_const_nhds (x := v) |>.mul
    (tendsto_const_nhds (x := a) |>.add h)).div
    (tendsto_const_nhds (x := v+a) |>.add h) (by simp; positivity)
  simp only [mul_zero, add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi'
  have hn' : 0 < (i : ℝ) := by positivity
  unfold residual
  dsimp
  rw [← div_eq_mul_inv, add_div' _ _ _ hn'.ne', add_div' _ _ _ hn'.ne']
  field_simp

theorem depth (hv : 0 < v) (hd : 0 < d) (hu : 0 < u) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Tendsto (fun i : ℕ => v*√(i*d)/(u*(i*(v+a)+c))) atTop (𝓝 0) := by
  have hi : Tendsto (fun i : ℕ => (i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := v) |>.mul
    (tendsto_const_nhds (x := d) |>.mul hi).sqrt).div
    (tendsto_const_nhds (x := u) |>.mul
    (tendsto_const_nhds (x := v+a) |>.add (tendsto_const_nhds (x := c) |>.mul hi)))
    (by simp only [mul_zero, add_zero]; positivity)
  simp only [mul_zero, add_zero, Real.sqrt_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi'
  have hn' : 0 < (i : ℝ) := by positivity
  dsimp
  rw [show d*(i : ℝ)⁻¹ = i*d/(i : ℝ)^2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hn'.le]
  field_simp

theorem cluster (m k v t : ℝ) :
    (m*k)^2*v+m*k^2*t = (m*k)*(m*k*v+k*t) ∧
    (m*k*v+k*t)+(v+t) = k*(m*v+t)+(v+t) := by constructor <;> ring

theorem clusterLimit (hv : 0 < v) {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    (∀ k : ℝ, 0 < k → v*t/(m*v+t) < v*(k*t+(v+t))/(k*(m*v+t)+(v+t))) ∧
    Tendsto (fun k : ℕ => v*(k*t+(v+t))/(k*(m*v+t)+(v+t))) atTop (𝓝 (v*t/(m*v+t))) := by
  have e : ∀ k : ℝ, v*(k*t+(v+t))/(k*(m*v+t)+(v+t)) =
      residual k (m*v) t (v+t) / m := by
    intro k
    unfold residual
    field_simp
  have f : v*t/(m*v+t) = m*v*t/(m*v+t)/m := by field_simp
  simp_rw [e, f]
  exact ⟨fun k hk => div_lt_div_of_pos_right
    (floorGap hk (mul_pos hm hv) ht.le (add_pos hv ht)) hm,
    (discovery (mul_pos hm hv) ht.le (v+t)).div_const m⟩

theorem precision (hn : 0 < n) (hv : 0 < v) (hu : 0 < u) (r : ℝ) :
    Tendsto (fun s : ℝ => beta n (v+s^2) u) (𝓝[>] 0) (𝓝 (u/√(n*v))) ∧
    Tendsto (fun s : ℝ => impact n v (v+s^2) (row n v (s^2) r) u)
      (𝓝[>] 0) (𝓝 (v*√(n*v)/(u*(n*v+v)))) ∧
    Tendsto (fun s : ℝ => residual n v (r*s^2) (v+(2-r)*s^2))
      (𝓝[>] 0) (𝓝 (v/(n+1))) := by
  have h : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using t.pow 2
  unfold beta impact row residual
  rw [show v/(n+1)=v*(n*(r*0)+(v+(2-r)*0))/(n*(v+r*0)+(v+(2-r)*0)) by
    simp; field_simp]
  refine ⟨?_, ?_, ?_⟩
  · have t := (tendsto_const_nhds (x := n) |>.mul
      (tendsto_const_nhds (x := v) |>.add h)).sqrt
    simp only [add_zero] at t
    exact tendsto_const_nhds.div t (by positivity)
  · have t := (tendsto_const_nhds (x := n) |>.mul
      (tendsto_const_nhds (x := v) |>.add h)).sqrt
    have g := (tendsto_const_nhds (x := n*v) |>.add
      (tendsto_const_nhds (x := 1+(n-1)*r) |>.mul h)).add
      (tendsto_const_nhds (x := v) |>.add h)
    simp only [mul_zero,add_zero] at t g
    exact (tendsto_const_nhds.mul t).div (tendsto_const_nhds.mul g) (by positivity)
  · have a := tendsto_const_nhds (x := r) |>.mul h
    have c := tendsto_const_nhds (x := v) |>.add (tendsto_const_nhds (x := 2-r) |>.mul h)
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.mul a).add c)).div
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add a)).add c) (by simp; positivity)

theorem bridge (n v t r : ℝ) :
    row n v t r+(v+t) = n*(v+r*t)+(v+(2-r)*t) ∧
    v*(row n v t r+(v+t)-n*v)/(row n v t r+(v+t)) =
      residual n v (r*t) (v+(2-r)*t) := by
  unfold row residual
  constructor <;> ring

theorem diverse (hv : 0 < v) (t : ℝ) :
    Tendsto (fun i : ℕ => residual i v 0 (v+2*t)) atTop (𝓝 0) := by
  simpa using discovery hv le_rfl (v+2*t)

theorem monoculture (hv : 0 < v) {r t : ℝ} (hr : 0 < r) (hu : r ≤ 1) (ht : 0 < t) :
    0 < v*(r*t)/(v+r*t) ∧
    (∀ n : ℝ, 0 < n → v*(r*t)/(v+r*t) < residual n v (r*t) (v+(2-r)*t)) ∧
    Tendsto (fun i : ℕ => residual i v (r*t) (v+(2-r)*t)) atTop (𝓝 (v*(r*t)/(v+r*t))) := by
  have h : 0 < 2-r := by linarith
  exact ⟨by positivity, fun _ hn => floorGap hn hv (by positivity) (by positivity),
    discovery hv (by positivity) _⟩

theorem equilibrium {t r : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 0 < t)
    (hr : 0 ≤ r) (hu : 0 < u) :
    0 < denom n v t r - row n v t r ∧
    (Market n v (v+t) (row n v t r) u x p ↔
      x = u/√(n*(v+t)) ∧ p = v*√(n*(v+t))/(u*denom n v t r)) := by
  have h : 0 < n := by linarith
  have k : 0 ≤ n-1 := sub_nonneg.mpr hn
  have b : 0 < row n v t r := by unfold row; positivity
  refine ⟨by rw [(accounting n v t r).1]; positivity, ?_⟩
  rw [auction h hv (add_pos hv ht) b hu]
  unfold beta impact
  rw [show row n v t r+(v+t)=denom n v t r by linarith [(accounting n v t r).1]]

theorem profitLimit (hn : 0 < n) (hv : 0 < v) (hu : 0 < u) (r : ℝ) :
    Tendsto (fun s : ℝ => v*u*√(n*(v+s^2))/denom n v (s^2) r)
      (𝓝[>] 0) (𝓝 (u*√(n*v)/(n+1))) := by
  have h := (precision hn hv hu r).2.1.mul_const (u^2)
  rw [show u*√(n*v)/(n+1) = v*√(n*v)/(u*(n*v+v))*u^2 by field_simp]
  apply h.congr
  intro s
  unfold impact denom row
  rw [show n*v+(1+(n-1)*r)*s^2+(v+s^2) = (n+1)*v+(2+(n-1)*r)*s^2 by ring]
  field_simp
end
end Fragility
