import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diamond volume in normalized null coordinates

Let U = L + r and V = L - r, with L = cT and 0 ≤ r < L.
At coordinates (a,b) in the unit square, the smaller of the cone bounds
on squared transverse radius is U V times the kernel below. The model
integrates the area of a transverse disk with longitudinal Jacobian U V / 2.
This file computes that iterated integral. No physical density law follows
from integration alone.
-/

namespace ATGSR.Volume

open intervalIntegral

def kernel (a b : ℝ) := min (a*b) ((1-a)*(1-b))

theorem slice (a : ℝ) (h : a ∈ Set.Icc (0:ℝ) 1) :
    (∫ b in (0:ℝ)..1, kernel a b) = (1/2:ℝ) * (a - a^2) := by
  have h0 : 0 ≤ 1-a := sub_nonneg.mpr h.2
  have h1 : 1-a ≤ 1 := sub_le_self _ h.1
  have hc : Continuous (kernel a) := by unfold kernel; fun_prop
  have hleft : (∫ b in (0:ℝ)..(1-a), kernel a b) =
      ∫ b in (0:ℝ)..(1-a), a*b := by
    apply integral_congr
    rw [Set.uIcc_of_le h0]
    intro b hb
    exact min_eq_left (by linarith only [hb.2])
  have hright : (∫ b in (1-a)..(1:ℝ), kernel a b) =
      ∫ b in (1-a)..(1:ℝ), (1-a)*(1-b) := by
    apply integral_congr
    rw [Set.uIcc_of_le h1]
    intro b hb
    exact min_eq_right (by linarith only [hb.1])
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1-a))
        (hc.intervalIntegrable (1-a) 1), hleft, hright]
  rw [integral_const_mul, integral_const_mul, integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x => x)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
  rw [integral_const, integral_id, integral_id, smul_eq_mul]
  ring

theorem normalized :
    (∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1, kernel a b) = 1/12 := by
  have h : (∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1, kernel a b) =
      ∫ a in (0:ℝ)..1, (1/2:ℝ) * (a - a^2) := by
    apply integral_congr
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact fun a ha => slice a ha
  rw [h, integral_const_mul, integral_sub (f := fun x => x) (g := fun x => x^2)
    (continuous_id.intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _)]
  rw [integral_id, integral_pow]
  norm_num

/-- At normalized coordinates a,b the two signal inequalities limit the squared
transverse radius to the product UV times the lens kernel. -/
theorem cone_bounds (L r a b d : ℝ) (h : 0 ≤ L^2-r^2) :
    let t := ((L+r)*a + (L-r)*b)/2
    let x := ((L+r)*a - (L-r)*b)/2
    (x^2+d ≤ t^2 ∧ (r-x)^2+d ≤ (L-t)^2) ↔ d ≤ (L^2-r^2)*kernel a b := by
  dsimp only
  rw [kernel, mul_min_of_nonneg _ _ h, le_min_iff]
  constructor <;> intro hab <;> constructor <;> linarith only [hab.1, hab.2]

/-- The absolute determinant of the linear map (a,b) to (ct,x). -/
theorem jacobian (L r : ℝ) (h : 0 ≤ L^2-r^2) :
    |((L+r)/2)*(-(L-r)/2) - ((L-r)/2)*((L+r)/2)| = (L^2-r^2)/2 := by
  rw [show ((L+r)/2)*(-(L-r)/2) - ((L-r)/2)*((L+r)/2) = -((L^2-r^2)/2) by ring,
      abs_neg, abs_of_nonneg (by linarith only [h])]

/-- The model uses disk area times the null Jacobian. -/
noncomputable def diamond (L r : ℝ) : ℝ :=
  ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1,
    (Real.pi * (L^2-r^2) * ((L^2-r^2)/2)) * kernel a b

theorem diamond_eq (L r : ℝ) : diamond L r = Real.pi / 24 * (L^2-r^2)^2 := by
  unfold diamond
  simp_rw [integral_const_mul]
  rw [normalized]
  ring

/-- W is the maximizing one-bit semiperimeter. A common constant density
rho gives a count quartic in W. -/
theorem count_eq (rho L r W : ℝ) (hW : W^2 = 27/16 * (L^2-r^2)) :
    rho * diamond L r = rho * Real.pi / 24 * (16/27)^2 * W^4 := by
  rw [diamond_eq, show W^4 = (W^2)^2 by ring, hW]
  ring

end ATGSR.Volume

#print axioms ATGSR.Volume.slice
#print axioms ATGSR.Volume.normalized
#print axioms ATGSR.Volume.cone_bounds
#print axioms ATGSR.Volume.jacobian
#print axioms ATGSR.Volume.diamond_eq
#print axioms ATGSR.Volume.count_eq
