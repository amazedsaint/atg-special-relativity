import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Two smooth scale factors in conformal time. The physical radius formula
for comoving endpoints and the flat FLRW curvature law are model inputs.
The normalized price divides the semiperimeter by 3√3/2.
-/
noncomputable section
namespace ATGGR.FLRW

def F (x : ℝ) := 16*x^9 - 24*x^7 + 9*x^5 - x^3
def p (x : ℝ) := 144*x^8 - 168*x^6 + 45*x^4 - 3*x^2
def q (x : ℝ) := 1152*x^7 - 1008*x^5 + 180*x^3 - 6*x
def r (x : ℝ) := 8064*x^6 - 5040*x^4 + 540*x^2 - 6

def clock (s x : ℝ) := x + s * F x / 3000
def scale (s x : ℝ) := 1 + s * p x / 3000
def slope (s x : ℝ) := s * q x / 3000
def accel (s x : ℝ) := s * r x / 3000
def readout (s x : ℝ) := scale s x * (1 - |x|)
def scalar (s x : ℝ) := 6 * accel s x / (scale s x)^3

theorem factor (x : ℝ) : F x = x^3 * (4*x^2-1)^2 * (x^2-1) := by
  unfold F
  ring

theorem F_deriv (x : ℝ) : HasDerivAt F (p x) x := by
  have d := hasDerivAt_id' x
  have h := (((((d.pow 9).const_mul 16).sub ((d.pow 7).const_mul 24)).add
    ((d.pow 5).const_mul 9)).sub (d.pow 3))
  convert h using 1
  · rfl
  · norm_num [p]
    ring

theorem p_deriv (x : ℝ) : HasDerivAt p (q x) x := by
  have d := hasDerivAt_id' x
  have h := (((((d.pow 8).const_mul 144).sub ((d.pow 6).const_mul 168)).add
    ((d.pow 4).const_mul 45)).sub ((d.pow 2).const_mul 3))
  convert h using 1
  · rfl
  · norm_num [q]
    ring

theorem q_deriv (x : ℝ) : HasDerivAt q (r x) x := by
  have d := hasDerivAt_id' x
  have h := (((((d.pow 7).const_mul 1152).sub ((d.pow 5).const_mul 1008)).add
    ((d.pow 3).const_mul 180)).sub (d.const_mul 6))
  convert h using 1
  · rfl
  · norm_num [r]
    ring

theorem clock_deriv (s x : ℝ) : HasDerivAt (clock s) (scale s x) x :=
  (hasDerivAt_id' x).add (((F_deriv x).const_mul s).div_const 3000)

theorem scale_deriv (s x : ℝ) : HasDerivAt (scale s) (slope s x) x :=
  (((p_deriv x).const_mul s).div_const 3000).const_add 1

theorem slope_deriv (s x : ℝ) : HasDerivAt (slope s) (accel s x) x :=
  ((q_deriv x).const_mul s).div_const 3000

theorem polynomial_bound (x : ℝ) (hx : |x| ≤ 1) : |p x| ≤ 360 * x^2 := by
  have h2 : x^2 ≤ 1 := by
    have h := mul_le_of_le_one_right (abs_nonneg x) hx
    rw [← sq, sq_abs] at h
    exact h.trans hx
  have h4 : x^4 ≤ x^2 := by
    linarith only [mul_le_of_le_one_right (sq_nonneg x) h2]
  have h6 : x^6 ≤ x^4 := by
    linarith only [mul_le_of_le_one_right (show 0 ≤ x^4 by positivity) h2]
  have h8 : x^8 ≤ x^6 := by
    linarith only [mul_le_of_le_one_right (show 0 ≤ x^6 by positivity) h2]
  unfold p
  apply abs_le.mpr
  constructor <;> linarith only [h4,h6,h8,show 0 ≤ x^8 by positivity]

theorem scale_bounds (s x : ℝ) (hs : |s| ≤ 1) (hx : |x| ≤ 1) :
    22/25 ≤ scale s x ∧ scale s x ≤ 1 + 3/25*|x| := by
  have h : |s*p x| ≤ 360*x^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (polynomial_bound x hx)
  have h2 := mul_le_of_le_one_right (abs_nonneg x) hx
  rw [← sq, sq_abs] at h2
  unfold scale
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,h2,hx]

theorem peak (s x : ℝ) (hs : |s| ≤ 1) (hx : |x| ≤ 1) :
    readout s x ≤ 1 - 19/25 * |x| := by
  obtain ⟨hl,hu⟩ := scale_bounds s x hs hx
  unfold readout
  linarith only [hu,mul_le_mul_of_nonneg_right hl (abs_nonneg x)]

theorem strict_peak (s x : ℝ) (hs : |s| ≤ 1) (hx : |x| ≤ 1) (hne : x ≠ 0) :
    readout s x < readout s 0 := by
  rw [show readout s 0 = 1 by norm_num [readout,scale,p]]
  linarith only [peak s x hs hx, abs_pos.mpr hne]

theorem readings (s : ℝ) :
    clock s (-1) = -1 ∧ clock s (-1/2) = -1/2 ∧ clock s 0 = 0 ∧
    clock s (1/2) = 1/2 ∧ clock s 1 = 1 ∧
    readout s (-1/2) = 1/2 ∧ readout s 0 = 1 ∧ readout s (1/2) = 1/2 := by
  norm_num [clock, F, readout,scale,p]

theorem opposite : scalar 1 0 = -3/250 ∧ scalar (-1) 0 = 3/250 := by
  norm_num [scalar,accel,scale,r,p]

/-- In cosmic time, assume the FLRW radial propagation equations on each
side of the switch. K is a common gain, H the Hubble rate and A = ä/a. -/
theorem switch_jets (Y K H A l r₁ ll rr : ℝ) (hy : 0 < Y)
    (hl : l = H*Y+K) (hr : r₁ = H*Y-K)
    (hll : ll = A*Y+H*K) (hrr : rr = A*Y-H*K) :
    (l-r₁)/2 = K ∧ (l+r₁)/(2*Y) = H ∧ (ll+rr)/(2*Y) = A := by
  have h : 2*Y ≠ 0 := by positivity
  refine ⟨by linarith, (div_eq_iff h).mpr ?_, (div_eq_iff h).mpr ?_⟩
  · linarith only [hl,hr]
  · linarith only [hll,hrr]

end ATGGR.FLRW
