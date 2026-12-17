import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-!
# Longitudinal boosts

Coordinates are differences, time is measured in length units, and speed is
measured in units of the common limiting speed. A standard configuration
has aligned, consistently oriented axes, with the transverse axes fixed.
The longitudinal map is linear. The two null directions have fixed labels.
Only the interval of the unit rest displacement is needed to set the scale.
-/

namespace ATGSR.Boost

/-- Time component of a boost with coefficients g and v. -/
def time (g v t x : ℝ) := g * (t - v * x)

/-- Longitudinal space component. -/
def space (g v t x : ℝ) := g * (x - v * t)

/-- For a linear map with rows (a,b) and (c,d), preservation of the
two labeled future null rays plus calibration of the unit rest displacement
imply reciprocal positive factors on t+x and t-x. -/
theorem reciprocal (a b c d : ℝ)
    (hr : a + b = c + d) (hl : a - b = -(c - d))
    (hpr : 0 < a + b)
    (hscale : a^2 - c^2 = 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ t x : ℝ,
      (a*t+b*x) + (c*t+d*x) = k*(t+x) ∧
      (a*t+b*x) - (c*t+d*x) = (t-x)/k := by
  have hc : c = b := by linarith only [hr, hl]
  have hd : d = a := by linarith only [hr, hl]
  subst c
  subst d
  have hrec : (a-b)*(a+b) = 1 := by linarith only [hscale]
  refine ⟨a+b, ?_, ?_⟩
  · exact hpr
  intro t x
  constructor
  · ring
  · apply (eq_div_iff (ne_of_gt hpr)).2
    calc
      _ = ((a-b)*(a+b))*(t-x) := by ring
      _ = t-x := by rw [hrec, one_mul]

/-- A null scaling and a specified moving origin force the familiar
Lorentz factor and both coordinate formulas. -/
theorem derive (k v : ℝ) (hk : 0 < k)
    (origin : k*(1+v) = (1-v)/k) :
    let g := (k + 1/k)/2
    0 < g ∧ 0 < 1-v^2 ∧ g^2*(1-v^2) = 1 ∧
    g = 1/Real.sqrt (1-v^2) ∧
    ∀ t x : ℝ,
      (k*(t+x)+(t-x)/k)/2 = time g v t x ∧
      (k*(t+x)-(t-x)/k)/2 = space g v t x := by
  let g := (k + 1/k)/2
  have hg : 0 < g := div_pos (add_pos hk (one_div_pos.mpr hk)) (by norm_num)
  have hkv : g*v = (1/k-k)/2 := by
    dsimp [g]
    rw [div_eq_mul_one_div (1-v)] at origin
    linarith only [origin]
  have hnorm : g^2*(1-v^2) = 1 := by
    calc
      _ = g^2 - (g*v)^2 := by ring
      _ = 1 := by rw [hkv]; dsimp [g]; field_simp; ring
  have hsub : 0 < 1-v^2 := by
    by_contra h
    have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) (le_of_not_gt h)
    linarith only [hnorm, h']
  have hsqrt : g = 1/Real.sqrt (1-v^2) := by
    have hp := Real.sqrt_pos_of_pos hsub
    apply (eq_div_iff (ne_of_gt hp)).2
    have hsq : (g*Real.sqrt (1-v^2))^2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hsub.le, hnorm]
    have hd : 0 < g*Real.sqrt (1-v^2) + 1 := by
      exact add_pos (mul_pos hg hp) zero_lt_one
    apply mul_right_cancel₀ (ne_of_gt hd)
    linarith only [hsq]
  refine ⟨hg, hsub, hnorm, hsqrt, ?_⟩
  intro t x
  change _ = time g v t x ∧ _ = space g v t x
  unfold time space
  constructor
  · rw [mul_sub, ← mul_assoc g v, hkv]
    dsimp [g]
    ring
  · rw [mul_sub, ← mul_assoc g v, hkv]
    dsimp [g]
    ring

/-- A calibrated future-oriented longitudinal linear map preserving the
two labeled null directions has a unique standard boost formula for
its specified moving origin. No value of the Lorentz factor is assumed. -/
theorem standard_boost (a b c d v : ℝ)
    (hr : a + b = c + d) (hl : a - b = -(c - d))
    (hpr : 0 < a + b) (hscale : a^2 - c^2 = 1) (ho : c+d*v = 0) :
    let g := 1/Real.sqrt (1-v^2)
    0 < 1-v^2 ∧ 0 < g ∧ g^2*(1-v^2) = 1 ∧
    ∀ t x : ℝ, a*t+b*x = time g v t x ∧ c*t+d*x = space g v t x := by
  obtain ⟨k,hk,hmap⟩ := reciprocal a b c d hr hl hpr hscale
  obtain ⟨h₁,h₂⟩ := hmap 1 v
  have origin : k*(1+v) = (1-v)/k := by linarith only [h₁,h₂,ho]
  obtain ⟨hg,hv,hn,hs,hex⟩ := derive k v hk origin
  dsimp only
  rw [← hs]
  refine ⟨hv,hg,hn,?_⟩
  intro t x
  obtain ⟨h₃,h₄⟩ := hmap t x
  obtain ⟨h₅,h₆⟩ := hex t x
  constructor
  · linarith only [h₃, h₄, h₅]
  · linarith only [h₃, h₄, h₆]

/-- Proper elapsed time along the moving origin. -/
theorem time_dilation (g v t : ℝ) (hg : 0 < g)
    (hn : g^2*(1-v^2) = 1) :
    time g v t (v*t) = t/g ∧ space g v t (v*t) = 0 := by
  constructor
  · apply (eq_div_iff (ne_of_gt hg)).2
    unfold time
    calc
      _ = g^2*(1-v^2)*t := by ring
      _ = t := by rw [hn, one_mul]
  · unfold space
    ring

/-- A stationary rod in the moving frame spans a fixed longitudinal
difference L. Sample its endpoints at equal laboratory times. -/
theorem length_contraction (g v x L : ℝ) (hg : 0 < g)
    (hrest : space g v 0 x = L) : x = L/g := by
  apply (eq_div_iff (ne_of_gt hg)).2
  unfold space at hrest
  linarith only [hrest]

/-- Two distinct longitudinal locations at equal laboratory time are
nonsimultaneous in a frame in relative motion. -/
theorem simultaneity (g v x : ℝ) (hg : 0 < g) (hv : v ≠ 0) (hx : x ≠ 0) :
    time g v 0 x ≠ 0 := by
  unfold time
  rw [zero_sub]
  exact mul_ne_zero (ne_of_gt hg) (neg_ne_zero.mpr (mul_ne_zero hv hx))

/-- The denominator is positive for subluminal frames and causal signals. -/
theorem denominator (v u : ℝ) (hv : 0 < 1-v^2) (hu : u^2 ≤ 1) :
    0 < 1-v*u := by
  linarith only [hv,hu,sq_nonneg (v-u)]

theorem velocity_addition (g v u t : ℝ) (hg : 0 < g) (ht : 0 < t)
    (hv : 0 < 1-v^2) (hu : u^2 ≤ 1) :
    0 < time g v t (u*t) ∧
    space g v t (u*t) / time g v t (u*t) = (u-v)/(1-v*u) := by
  have hd := denominator v u hv hu
  have he : time g v t (u*t) = g*((1-v*u)*t) := by unfold time; ring
  have hp : 0 < time g v t (u*t) := by rw [he]; exact mul_pos hg (mul_pos hd ht)
  refine ⟨hp, ?_⟩
  apply (div_eq_div_iff (ne_of_gt hp) (ne_of_gt hd)).2
  unfold time space
  ring

theorem signal_invariance (v u : ℝ) (hv : 0 < 1-v^2) (hu : u^2 = 1) :
    (u-v)/(1-v*u) = u := by
  apply (div_eq_iff (ne_of_gt (denominator v u hv hu.le))).2
  linarith only [congrArg (fun s : ℝ => v*s) hu]

end ATGSR.Boost

#print axioms ATGSR.Boost.reciprocal
#print axioms ATGSR.Boost.derive
#print axioms ATGSR.Boost.standard_boost
#print axioms ATGSR.Boost.time_dilation
#print axioms ATGSR.Boost.length_contraction
#print axioms ATGSR.Boost.simultaneity
#print axioms ATGSR.Boost.denominator
#print axioms ATGSR.Boost.velocity_addition
#print axioms ATGSR.Boost.signal_invariance
