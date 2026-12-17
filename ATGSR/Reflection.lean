import ATGSR.Design

/-!
# Complementary sampling times

Reflection in the midpoint plane exchanges the two ball constraints.
With coordinates relative to the interpolated endpoint, the longitudinal
component changes sign and transverse components stay fixed.
-/

namespace ATGSR.Reflection
open SpecialRelativity ATGSR.Slices

noncomputable def mirror (p : Point) : Point := ⟨-p.x,p.y,p.z⟩

theorem reflect_fits {p : Point} {s T r : ℝ} (h : fits p s T r) :
    fits (mirror p) (1-s) T r := by
  simp only [fits,mirror] at *
  constructor
  · linarith only [h.2]
  · linarith only [h.1]

theorem reflect_distance (p q : Point) :
    dist2 (mirror p) (mirror q) = dist2 p q := by
  simp only [dist2,mirror]
  ring

theorem reflect_feasible {s T r w : ℝ} (h : feasible s T r w) :
    feasible (1-s) T r w := by
  obtain ⟨p,q,d,a,b,c,hs,ht,hp,hq,hd,ha,hb,hc,e,f,g,hw⟩ := h
  exact ⟨mirror p,mirror q,mirror d,a,b,c,sub_nonneg.mpr ht,sub_le_self _ hs,
    reflect_fits hp,reflect_fits hq,reflect_fits hd,ha,hb,hc,
    e.trans (reflect_distance p q).symm,f.trans (reflect_distance q d).symm,
    g.trans (reflect_distance d p).symm,hw⟩

theorem reflect_best {s T r w : ℝ} (h : Best s T r w) : Best (1-s) T r w := by
  refine ⟨reflect_feasible h.1,?_⟩
  intro v hv
  have back := reflect_feasible hv
  rw [sub_sub_cancel] at back
  exact h.2 v back

theorem paired {s T r w : ℝ} (h : Best ((1-|1-2*s|)/2) T r w) : Best s T r w := by
  by_cases hs : 0 ≤ 1-2*s
  · rw [abs_of_nonneg hs,show (1-(1-2*s))/2 = s by ring] at h
    exact h
  · rw [abs_of_neg (lt_of_not_ge hs),show (1- -(1-2*s))/2 = 1-s by ring] at h
    have back := reflect_best h
    rwa [sub_sub_cancel] at back

end ATGSR.Reflection
