import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! The projection of the signal diamond onto longitudinal coordinates
is exactly a square in normalized null coordinates. -/

namespace ATGSR.NullDomain

theorem cone_iff (t x : ℝ) :
    (0 ≤ t ∧ x^2 ≤ t^2) ↔ (0 ≤ t+x ∧ 0 ≤ t-x) := by
  constructor
  · rintro ⟨ht, hx⟩
    have h := (sq_le_sq.mp hx)
    rw [abs_of_nonneg ht, abs_le] at h
    constructor <;> linarith only [h.1, h.2]
  · rintro ⟨hp, hm⟩
    exact ⟨by linarith only [hp, hm], by linarith only [mul_nonneg hp hm]⟩

/-- Project the two signal inequalities by existentially removing transverse
coordinates. A zero transverse displacement witnesses the converse. -/
theorem projection (L r t x : ℝ) :
    (∃ y z : ℝ, 0 ≤ t ∧ t ≤ L ∧ x^2+y^2+z^2 ≤ t^2 ∧
      (r-x)^2+y^2+z^2 ≤ (L-t)^2) ↔
    ((0 ≤ t ∧ x^2 ≤ t^2) ∧ (0 ≤ L-t ∧ (r-x)^2 ≤ (L-t)^2)) := by
  constructor
  · rintro ⟨y, z, ht, ht', h, h'⟩
    exact ⟨⟨ht, by linarith only [h, sq_nonneg y, sq_nonneg z]⟩,
      ⟨sub_nonneg.mpr ht', by linarith only [h', sq_nonneg y, sq_nonneg z]⟩⟩
  · rintro ⟨⟨ht, h⟩, h', h''⟩
    exact ⟨0, 0, ht, sub_nonneg.mp h', by simpa using h, by simpa using h''⟩

theorem unit_square (L r t x : ℝ) (hu : 0 < L+r) (hv : 0 < L-r) :
    (∃ y z : ℝ, 0 ≤ t ∧ t ≤ L ∧ x^2+y^2+z^2 ≤ t^2 ∧
      (r-x)^2+y^2+z^2 ≤ (L-t)^2) ↔
    ((0 ≤ (t+x)/(L+r) ∧ (t+x)/(L+r) ≤ 1) ∧
      (0 ≤ (t-x)/(L-r) ∧ (t-x)/(L-r) ≤ 1)) := by
  rw [projection, cone_iff, cone_iff, le_div_iff₀ hu, div_le_iff₀ hu,
      le_div_iff₀ hv, div_le_iff₀ hv]
  constructor <;> rintro ⟨⟨a,b⟩, c,d⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem inverse (L r t x : ℝ) (hu : 0 < L+r) (hv : 0 < L-r) :
    let a := (t+x)/(L+r)
    let b := (t-x)/(L-r)
    (((L+r)*a + (L-r)*b)/2, ((L+r)*a - (L-r)*b)/2) = (t,x) := by
  dsimp only
  rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne']
  apply Prod.ext <;> dsimp only <;> ring

theorem forward (L r a b : ℝ) (hu : 0 < L+r) (hv : 0 < L-r) :
    let t := ((L+r)*a + (L-r)*b)/2
    let x := ((L+r)*a - (L-r)*b)/2
    ((t+x)/(L+r), (t-x)/(L-r)) = (a,b) := by
  dsimp only
  apply Prod.ext <;> dsimp only <;> apply (div_eq_iff (by first | exact hu.ne' | exact hv.ne')).mpr <;> ring

end ATGSR.NullDomain

#print axioms ATGSR.NullDomain.cone_iff
#print axioms ATGSR.NullDomain.projection
#print axioms ATGSR.NullDomain.unit_square
#print axioms ATGSR.NullDomain.inverse
#print axioms ATGSR.NullDomain.forward
