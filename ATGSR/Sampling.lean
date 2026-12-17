import ATGSR.Reflection
import ATGSR.Optimal

/-!
# Identification by fixed interior time slices

Two slices missing the midpoint have identical optimal readouts at rest
and at some positive speed. For designs using the midpoint, the sharp
inverse bound of four holds exactly at the quarter or three-quarter slice.
-/

namespace ATGSR.Sampling
open ATGSR.Slices ATGSR.Design ATGSR.Reflection ATGSR.Optimal

def Interior (s : ℝ) : Prop := 0 < s ∧ s < 1 ∧ s ≠ 1/2

theorem param {s : ℝ} (hs : Interior s) : 0 < |1-2*s| ∧ |1-2*s| < 1 := by
  refine ⟨abs_pos.mpr (fun h => hs.2.2 (by linarith)),abs_lt.mpr ?_⟩
  constructor <;> linarith only [hs.1,hs.2.1]

theorem readout {s T r : ℝ} (h : r^2 < T^2) (hs : Interior s) :
    ∃ u w, Best s T r u ∧ Best (1/2) T r w ∧ 0 < w^2 ∧
      u^2/w^2 = response |1-2*s| (r^2/T^2) := by
  obtain ⟨u,w,hu,hw,hp,he⟩ := measurement T r _ h (param hs).1 (param hs).2
  exact ⟨u,w,paired hu,hw,hp,he⟩

/-- Every input used in the conditioning theorem occurs in the model. -/
theorem realized {s B : ℝ} (hs : Interior s) (h0 : 0 ≤ B) (h1 : B < 1) :
    ∃ u w, Best s 1 (Real.sqrt B) u ∧ Best (1/2) 1 (Real.sqrt B) w ∧ 0 < w^2 ∧
      u^2/w^2 = response |1-2*s| B := by
  have ht : (Real.sqrt B)^2 < (1:ℝ)^2 := by rwa [Real.sq_sqrt h0, one_pow]
  obtain ⟨u,w,hu,hw,hp,he⟩ := readout ht hs
  rw [Real.sq_sqrt h0, one_pow, div_one] at he
  exact ⟨u,w,hu,hw,hp,he⟩

theorem nonnegative {s T r w : ℝ} (h : Best s T r w) : 0 ≤ w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ha,hb,hc,_,_,_,e⟩ := h.1
  linarith only [ha,hb,hc,e]

theorem plateau {s r : ℝ} (hs : Interior s) (h : r^2 ≤ |1-2*s|) :
    ∃ u, Best s 1 0 u ∧ Best s 1 r u := by
  have ha := (param hs).1
  have hb := (param hs).2
  obtain ⟨u,hu,h1⟩ := first_branch 1 0 _ ha hb (by simp [ha.le])
  obtain ⟨v,hv,h2⟩ := first_branch 1 r _ ha hb (by simpa using h)
  have he := (sq_eq_sq₀ (nonnegative hu) (nonnegative hv)).mp (by linarith only [h1,h2])
  rw [← he] at hv
  exact ⟨u,paired hu,paired hv⟩

/-- Even exact unnormalized scores fail to identify speed if both sample
times are interior and different from the midpoint. T is fixed to one. -/
theorem ambiguous {s t : ℝ} (hs : Interior s) (ht : Interior t) :
    ∃ r u v : ℝ, 0 < r ∧ r < 1 ∧
      Best s 1 0 u ∧ Best t 1 0 v ∧ Best s 1 r u ∧ Best t 1 r v := by
  let B := min |1-2*s| |1-2*t|
  have hb : 0 < B := lt_min (param hs).1 (param ht).1
  have h1 : B < 1 := (min_le_left _ _).trans_lt (param hs).2
  have he := Real.sq_sqrt hb.le
  obtain ⟨u,hu,hv⟩ := plateau hs (he.trans_le (min_le_left _ _))
  obtain ⟨v,hw,hz⟩ := plateau ht (he.trans_le (min_le_right _ _))
  exact ⟨Real.sqrt B,u,v,Real.sqrt_pos.mpr hb,by nlinarith only [he,h1],hu,hw,hv,hz⟩

theorem optimal_times {s : ℝ} (hs : Interior s) :
    InverseBound |1-2*s| 4 ↔ s = 1/4 ∨ s = 3/4 := by
  rw [equality (param hs).1 (param hs).2]
  by_cases hh : 0 ≤ 1-2*s
  · rw [abs_of_nonneg hh]
    constructor
    · intro h; left; linarith
    · rintro (h|h) <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hh)]
    constructor
    · intro h; right; linarith
    · rintro (h|h) <;> linarith

end ATGSR.Sampling
