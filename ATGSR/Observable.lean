import ATGSR.Clock
import ATGSR.Bridge

/-!
# Rigidity from attained positive maxima alone

The observable is defined by a feasible triangle and a universal upper
bound over all feasible triangles. The hypotheses on F in
peak_rigidity use only the observable itself.
-/

namespace ATGSR.Observable
open ATGSR.Rigidity ATGSR.Bridge SpecialRelativity

def peak (x : E) (w : ℝ) : Prop :=
  0 < w ∧ Clock.maximum |x 0| (spatial x) w

theorem interval (x : E) : |x 0|^2 - spatial x ^ 2 = Q x := by
  have hs : 0 ≤ x 1^2 + x 2^2 + x 3^2 := by positivity
  rw [sq_abs, spatial, Real.sq_sqrt hs]
  simp only [Q, pair, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- A positive attainable score forces a strictly timelike separation. -/
theorem positive (T r w : ℝ) (hw : 0 < w) (ha : attainable T r w) :
    0 < T^2-r^2 := by
  obtain ⟨s,h⟩ := ha
  have hb : Slices.feasible s T r w := h
  obtain ⟨_,_,_,_,_,_,hs,hs',_⟩ := h
  have hu := Slices.upper hs hs' hb
  rw [show Slices.rad s s T r = s*(1-s)*(T^2-r^2) by unfold Slices.rad; ring] at hu
  by_contra! hn
  have hz := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (sub_nonneg.mpr hs')) hn
  linarith only [hu,hz,sq_pos_of_pos hw]

theorem peak_iff (x : E) (w : ℝ) :
    peak x w ↔ 0 < w ∧ w^2 = 27/16 * Q x := by
  constructor
  · rintro ⟨hw,ha,hb⟩
    have h := (positive _ _ _ hw ha).le
    have best := Clock.exact_maximum _ _ h
    have eq := le_antisymm (best.2 _ ha) (hb _ best.1)
    exact ⟨hw,by rw [eq, Clock.squared _ _ h, interval]⟩
  · rintro ⟨hw,he⟩
    have hq : 0 ≤ |x 0|^2 - spatial x ^ 2 := by
      rw [interval]
      linarith only [he,sq_nonneg w]
    have eq : w^2 = (Clock.score |x 0| (spatial x))^2 := by
      rw [Clock.squared _ _ hq, interval, he]
    have hn : 0 ≤ Clock.score |x 0| (spatial x) := by unfold Clock.score; positivity
    have hw' := (sq_eq_sq₀ hw.le hn).mp eq
    exact ⟨hw, hw'.symm ▸ Clock.exact_maximum _ _ hq⟩

theorem detectable (x : E) : (∃ w, peak x w) ↔ 0 < Q x := by
  constructor
  · rintro ⟨w,hw⟩
    rw [← interval]
    exact positive _ _ w hw.1 hw.2.1
  · intro hq
    have h : 0 < |x 0|^2 - spatial x ^ 2 := by rwa [interval]
    exact ⟨Clock.score |x 0| (spatial x), by unfold Clock.score; positivity, Clock.exact_maximum _ _ h.le⟩

/-- Only forward preservation of positive optima is required. -/
theorem peak_rigidity (F : E → E)
    (obs : ∀ x y w, peak (x-y) w → peak (F x-F y) w) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x y, pair (L x) (L y) = pair x y) ∧
      ∀ p, F p = F 0 + L p := by
  apply global_rigidity F
  intro x y h
  obtain ⟨w,hw⟩ := (detectable (x-y)).mpr h
  have h1 := ((peak_iff _ _).mp hw).2
  have h2 := ((peak_iff _ _).mp (obs x y w hw)).2
  linarith only [h1,h2]

/-- The inverse formula is unchanged by a common nonzero readout factor. -/
theorem shared_scale {T r u w m : ℝ} (ht : r^2 < T^2) (hm : m ≠ 0)
    (hu : Slices.Best (1/4) T r u) (hw : Slices.Best (1/2) T r w) :
    Slices.decode ((m*u)^2/(m*w)^2) = r^2/T^2 := by
  rw [mul_pow,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 hm)]
  exact Slices.any_best ht hu hw

end ATGSR.Observable
