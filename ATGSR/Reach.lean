import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite scalar reach law on nonnegative durations.
All statements concern a single chart. A common rate across charts,
nonzero reach and the shape of the reachable set are separate hypotheses. -/

namespace ATGSR.Reach

/-- Nonnegative additive reach is linear even without assuming continuity. -/
theorem linear_on_nonnegative (f : ℝ → ℝ)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (ha : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (t : ℝ) (ht : 0 ≤ t) : f t = t * f 1 := by
  have h0 : f 0 = 0 := by
    have h := ha 0 0 le_rfl le_rfl
    rw [zero_add] at h
    linarith
  have hm (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
    have hd := sub_nonneg.mpr hxy
    have h := ha x (y-x) hx hd
    rw [add_sub_cancel] at h
    linarith only [h, hn _ hd]
  have hnat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : f (n*x) = n * f x := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (mul_nonneg (Nat.cast_nonneg n) hx) hx, ih]
      ring
  have hconst (n : ℕ) : f n = n * f 1 := by
    simpa only [mul_one] using hnat 1 zero_le_one n
  have h1 := hn 1 zero_le_one
  have bound (n : ℕ) :
      -(f 1) ≤ n*(f t - t*f 1) ∧ n*(f t - t*f 1) ≤ f 1 := by
    let m := ⌊(n:ℝ)*t⌋₊
    have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
    have hn0 : 0 ≤ (n:ℝ)*t := mul_nonneg (Nat.cast_nonneg n) ht
    have hl : (m:ℝ) ≤ n*t := Nat.floor_le hn0
    have hu : (n:ℝ)*t ≤ m+1 := (Nat.lt_floor_add_one _).le
    have hl' := hm m (n*t) hm0 hl
    have hu' := hm (n*t) (m+1) hn0 hu
    rw [hconst, hnat t ht] at hl'
    rw [hnat t ht, ha _ _ hm0 zero_le_one, hconst] at hu'
    constructor
    · linarith only [hl', mul_le_mul_of_nonneg_right hu h1]
    · linarith only [hu', mul_le_mul_of_nonneg_right hl h1]
  rcases lt_trichotomy (f t) (t*f 1) with h|h|h
  · have hd := sub_pos.mpr h
    obtain ⟨n, hlt⟩ := exists_nat_gt (f 1 / (t*f 1 - f t))
    linarith only [(bound n).1, (div_lt_iff₀ hd).mp hlt]
  · exact h
  · have hd := sub_pos.mpr h
    obtain ⟨n, hlt⟩ := exists_nat_gt (f 1 / (f t - t*f 1))
    linarith only [(bound n).2, (div_lt_iff₀ hd).mp hlt]

end ATGSR.Reach

#print axioms ATGSR.Reach.linear_on_nonnegative
