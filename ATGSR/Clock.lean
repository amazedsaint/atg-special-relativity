import ATGSR.ThreeSites
import ATGSR.Slices
import ATGSR.Volume

/-!
# Linking the spatial score and the calibrated integral
No dimensioned time is inferred without a choice of speed and units.
All inequalities describe mathematical reachability.
-/

namespace ATGSR.Clock
open SpecialRelativity
noncomputable section

def score (T r : ℝ) : ℝ := 3 * Real.sqrt 3 / 4 * Real.sqrt (T^2-r^2)

def maximum (T r w : ℝ) : Prop :=
  attainable T r w ∧ ∀ v, attainable T r v → v ≤ w

theorem exact_maximum (T r : ℝ) (h : 0 ≤ T^2-r^2) :
    maximum T r (score T r) := by
  let d := Real.sqrt (T^2-r^2)
  let l := Real.sqrt 3 * d / 2
  have hd : d^2 = T^2-r^2 := Real.sq_sqrt h
  have hl : 0 ≤ l := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have h2 : l^2 = 3*d^2/4 := by
    unfold l
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have e : score T r = 3*l/2 := by unfold score l d; ring
  rw [e]
  exact atg_maximum T r d l hd hl h2

theorem squared (T r : ℝ) (h : 0 ≤ T^2-r^2) :
    (score T r)^2 = 27/16*(T^2-r^2) := by
  unfold score
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sq_sqrt h]
  ring

theorem midpoint_maximizes {T r w : ℝ} (ht : r^2 < T^2)
    (hb : Slices.Best (1/2) T r w) : w = score T r := by
  obtain ⟨v,hv,he⟩ := Slices.midpoint T r ht
  have hu := le_antisymm (hb.2 v hv.1) (hv.2 w hb.1)
  have hw : 0 ≤ v := by
    obtain ⟨p,q,h,a,b,c,_,_,_,_,_,ha,hb',hc,h1,h2,h3,h4⟩ := hv.1
    linarith only [ha,hb',hc,h4]
  have hs : 0 ≤ score T r := by unfold score; positivity
  rw [← hu]
  have hd : v^2 = (score T r)^2 := by rw [squared T r (sub_nonneg.mpr ht.le)]; linarith only [he]
  exact (sq_eq_sq₀ hw hs).mp hd

/-- The value appearing in the quartic law is an attained global optimum. -/
theorem calibrated_price (T r ρ : ℝ) (h : 0 ≤ T^2-r^2) :
    maximum T r (score T r) ∧
    ρ * Volume.diamond T r = ρ * Real.pi / 24 * (4 * score T r / (3 * Real.sqrt 3))^4 ∧
    4 * score T r / (3 * Real.sqrt 3) = Real.sqrt (T^2-r^2) := by
  have he : 4 * score T r / (3 * Real.sqrt 3) = Real.sqrt (T^2-r^2) := by
    apply (div_eq_iff (by positivity : 3 * Real.sqrt 3 ≠ 0)).mpr
    unfold score
    ring
  refine ⟨exact_maximum T r h,?_,he⟩
  rw [Volume.diamond_eq,he,show (Real.sqrt (T^2-r^2))^4 =
    ((Real.sqrt (T^2-r^2))^2)^2 by ring,Real.sq_sqrt h]
  ring

/-- Countermodel to identification without a common density. -/
theorem scale_ambiguity :
    (1:ℝ) * Volume.diamond 1 0 = (1/16:ℝ) * Volume.diamond 2 0 ∧
    score 1 0 ≠ score 2 0 := by
  constructor
  · rw [Volume.diamond_eq, Volume.diamond_eq]; ring
  · intro he
    have t := squared 1 0 (by norm_num)
    rw [he, squared 2 0 (by norm_num)] at t
    norm_num at t

/-- A fully numerical check of the example in the text, in squared units. -/
theorem example_3_5 :
    (score 10 6)^2 = (4/5:ℝ)^2 * (score 10 0)^2 ∧
    Volume.diamond 10 6 = (256/625:ℝ)*Volume.diamond 10 0 ∧
    Slices.decode (25/64) = (3/5:ℝ)^2 := by
  rw [squared 10 6 (by norm_num),squared 10 0 (by norm_num),
      Volume.diamond_eq,Volume.diamond_eq]
  norm_num [Slices.decode]
  ring

end
end ATGSR.Clock

namespace ATGSR.Clock

/-- Apply the shared-index coefficient with two values. The wire theorem itself
is an external input. Here the score is simply a specified objective. -/
theorem binary_coefficient (p : ℝ) :
    (p/2) * (Real.log 2 / Real.log 2) = p/2 := by
  rw [div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one]

/-- Time can be measured in any consistent length units in this example.
Both scores in the example are attained maxima. -/
theorem example_two_slices :
    ∃ u w : ℝ, Slices.Best (1/4) 10 6 u ∧ Slices.Best (1/2) 10 6 w ∧
      u^2 / w^2 = 25/64 ∧ Slices.decode (u^2/w^2) = 9/25 := by
  obtain ⟨u,hu,he⟩ := Slices.early 10 6 (by norm_num)
  obtain ⟨w,hw,hf⟩ := Slices.midpoint 10 6 (by norm_num)
  have ht : u^2 / w^2 = 25/64 := by
    apply (div_eq_iff (by linarith only [hf] : w^2 ≠ 0)).mpr
    linarith only [he,hf]
  refine ⟨u,w,hu,hw,ht,?_⟩
  rw [ht]
  norm_num [Slices.decode]

end ATGSR.Clock
