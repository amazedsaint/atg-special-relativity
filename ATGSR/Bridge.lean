import ATGSR.Rigidity
import ATGSR.Volume

/-!
# From a common calibrated count to a global Lorentz map

Use the two-cone iterated integral from Volume. The clock comparison
assumes that observers agree on the inventory of each timelike diamond
and use the same positive density. Timelike here means positive squared
interval. This permits time reversal.
-/

noncomputable section
namespace ATGSR.Bridge
open ATGSR.Rigidity

def spatial (x : E) : ℝ := Real.sqrt (x 1^2 + x 2^2 + x 3^2)

def records (ρ : ℝ) (x : E) : ℝ := ρ * Volume.diamond |x 0| (spatial x)

theorem records_eq (ρ : ℝ) (x : E) :
    records ρ x = ρ * (Real.pi / 24) * Q x ^ 2 := by
  have hsq : 0 ≤ x 1^2 + x 2^2 + x 3^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hQ : |x 0| ^ 2 - spatial x ^ 2 = Q x := by
    rw [sq_abs, spatial, Real.sq_sqrt hsq]
    simp only [Q, pair, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [records, Volume.diamond_eq, hQ, mul_assoc]

theorem recover (ρ : ℝ) (hρ : 0 < ρ) (x y : E)
    (hx : 0 < Q x) (hy : 0 < Q y) (hc : records ρ x = records ρ y) :
    Q x = Q y := by
  rw [records_eq, records_eq] at hc
  have hpos : 0 < ρ * (Real.pi / 24) := mul_pos hρ (div_pos Real.pi_pos (by norm_num))
  have hs := mul_left_cancel₀ (ne_of_gt hpos) hc
  have hz : (Q x - Q y) * (Q x + Q y) = 0 := by linarith only [hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos hx hy)))

/-- A map on all flat spacetime that sends timelike pairs to timelike pairs
and preserves the calibrated diamond count on those pairs is affine Lorentz. -/
theorem calibrated_rigidity (ρ : ℝ) (hρ : 0 < ρ) (F : E → E)
    (timelike : ∀ x y, 0 < Q (x-y) → 0 < Q (F x-F y))
    (same : ∀ x y, 0 < Q (x-y) → records ρ (F x-F y) = records ρ (x-y)) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x y, pair (L x) (L y) = pair x y) ∧
      ∀ p, F p = F 0 + L p :=
  global_rigidity F fun x y h =>
    recover ρ hρ _ _ (timelike x y h) h (same x y h)

end ATGSR.Bridge

#print axioms ATGSR.Bridge.records_eq
#print axioms ATGSR.Bridge.recover
#print axioms ATGSR.Bridge.calibrated_rigidity
