import ATGSR.ThreeSites
import Mathlib.Analysis.Real.Sqrt

/-!
# Constrained optima on a prescribed time slice

The time budget T is expressed in length units. Coordinates are relative to
the spatial point (s*r,0,0), as in ThreeSites. Moving the center of the
enclosing sphere to (k*r,0,0) gives a sharp bound away from the midpoint.
-/
namespace ATGSR.Slices
open SpecialRelativity

def feasible (s T r w : ℝ) : Prop :=
  ∃ (p q h : Point) (a b c : ℝ),
    0 ≤ s ∧ s ≤ 1 ∧ fits p s T r ∧ fits q s T r ∧ fits h s T r ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a^2 = dist2 p q ∧ b^2 = dist2 q h ∧ c^2 = dist2 h p ∧ w = (a+b+c)/2

def Best (s T r w : ℝ) : Prop :=
  feasible s T r w ∧ ∀ v, feasible s T r v → v ≤ w

def rad (s k T r : ℝ) : ℝ :=
  (1-k)*s^2*T^2 + k*(1-s)^2*T^2 - k*(1-k)*r^2

def sq (p : Point) (s k r : ℝ) : ℝ :=
  (p.x+(s-k)*r)^2+p.y^2+p.z^2

theorem enclosing {p : Point} {s k T r : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hp : fits p s T r) : sq p s k r ≤ rad s k T r := by
  have e := mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.mpr hk')
  have f := mul_le_mul_of_nonneg_left hp.2 hk
  unfold sq rad
  linarith only [e,f]

theorem upper {s k T r w : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hw : feasible s T r w) : 4*w^2 ≤ 27*rad s k T r := by
  obtain ⟨p,q,h,a,b,c,_,_,hp,hq,hh,_,_,_,ha,hb,hc,rfl⟩ := hw
  have u := enclosing hk hk' hp
  have v := enclosing hk hk' hq
  have z := enclosing hk hk' hh
  unfold sq at u v z
  unfold dist2 at ha hb hc
  have hs : a^2+b^2+c^2 ≤ 9 * rad s k T r := by
    linarith only [u,v,z,ha,hb,hc,sq_nonneg (p.x+q.x+h.x+3*(s-k)*r),
      sq_nonneg (p.y+q.y+h.y),sq_nonneg (p.z+q.z+h.z)]
  linarith only [hs, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

/-- A sphere bound is tight if its transverse equator fits inside both balls. -/
theorem sharp {s k T r U : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hU : 0 ≤ U) (he : rad s k T r = U)
    (h1 : k^2*r^2 + U ≤ s^2*T^2)
    (h2 : (k-1)^2*r^2 + U ≤ (1-s)^2*T^2) :
    ∃ w, Best s T r w ∧ 4*w^2 = 27*U := by
  let R := Real.sqrt U
  let d := Real.sqrt (3*U)
  have hR : R^2 = U := Real.sq_sqrt hU
  have hd : d^2 = 3*U := Real.sq_sqrt (by linarith)
  have hn : 0 ≤ d := Real.sqrt_nonneg _
  have hx : 4*(3*d/2)^2 = 27*U := by linarith only [hd]
  refine ⟨3*d/2, ⟨?_,?_⟩, hx⟩
  · refine ⟨⟨(k-s)*r,R,0⟩,⟨(k-s)*r,-R/2,d/2⟩,⟨(k-s)*r,-R/2,-d/2⟩,
      d,d,d,hs,hs',?_,?_,?_,hn,hn,hn,?_,?_,?_,?_⟩
    all_goals try simp only [fits,dist2]
    all_goals try constructor
    all_goals linarith only [hd,hR,h1,h2]
  · intro v hv
    have hup := upper hk hk' hv
    rw [he] at hup
    by_contra! hf
    have hh := mul_pos (show 0 < v-3*d/2 by linarith) (show 0 < v+3*d/2 by linarith)
    linarith only [hh,hx,hup]

theorem midpoint (T r : ℝ) (ht : r^2 < T^2) :
    ∃ w, Best (1/2) T r w ∧ 4*w^2 = 27*((T^2-r^2)/4) := by
  apply sharp (k:=1/2) <;> (try unfold rad) <;> linarith

theorem early (T r : ℝ) (h : 2*r^2 ≤ T^2) :
    ∃ w, Best (1/4) T r w ∧ 4*w^2 = 27*(T^2/16) := by
  apply sharp (k:=0) <;> (try unfold rad) <;> linarith [sq_nonneg T]

theorem late (T r : ℝ) (h : T^2 < 2*r^2) (ht : r^2 < T^2) :
    ∃ w, Best (1/4) T r w ∧ 64*r^2*w^2 = 27*(T^2-r^2)*(4*r^2-T^2) := by
  have hpos : 0 < r^2 := by linarith
  let k := (2*r^2-T^2)/(4*r^2)
  have hden : 0 < 4*r^2 := by linarith
  have rel : k*(4*r^2) = 2*r^2-T^2 := div_mul_cancel₀ _ hden.ne'
  have hk : 0 ≤ k := div_nonneg (by linarith) hden.le
  have hk' : k ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  let U := T^2/16 - k^2*r^2
  have idn : 16*r^2*U = (T^2-r^2)*(4*r^2-T^2) := by
    unfold U
    linarith only [congrArg (fun x : ℝ => x^2) rel]
  have hu : 0 ≤ U := by
    have e := mul_pos (show 0 < T^2-r^2 by linarith) (show 0 < 4*r^2-T^2 by linarith)
    by_contra! hh
    have f := mul_neg_of_pos_of_neg (show 0 < 16*r^2 by linarith) hh
    linarith only [idn,e,f]
  have hrad : rad (1/4) k T r = U := by
    unfold rad U
    linarith only [congrArg (fun x : ℝ => k*x) rel]
  obtain ⟨w,hw,he⟩ := sharp (s:=1/4) (by norm_num) (by norm_num) hk hk' hu hrad
    (by unfold U; linarith) (by unfold U; linarith only [rel])
  refine ⟨w,hw,?_⟩
  linarith only [idn,congrArg (fun x : ℝ => 16*r^2*x) he]

end ATGSR.Slices

namespace ATGSR.Slices

/-- Decode squared speed from the ratio of *squared* quarter and midpoint optima.
The branch is selected only from the observation. -/
noncomputable def decode (z : ℝ) : ℝ :=
  if z ≤ 1/2 then 1 - 1/(4*z) else 1/(4*(1-z))

theorem low_inverse (T r z : ℝ) (ht : r^2 < T^2)
    (h : 2*r^2 ≤ T^2) (hz : 4*z*(T^2-r^2) = T^2) :
    z ≤ 1/2 ∧ decode z = r^2/T^2 := by
  have hp : 0 < T^2 := lt_of_le_of_lt (sq_nonneg _) ht
  have hq : 0 < T^2-r^2 := by linarith
  have hl : z ≤ 1/2 := by
    by_contra! hf
    linarith only [mul_pos (sub_pos.mpr hf) hq,hz,h]
  have hn : 4*z ≠ 0 := by intro hh; rw [hh,zero_mul] at hz; linarith
  refine ⟨hl,?_⟩
  rw [decode, ite_eq_left hl]
  apply (eq_div_iff hp.ne').mpr
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  have ee : T^2/(4*z) = T^2-r^2 := (div_eq_iff hn).mpr (by linarith only [hz])
  rw [ee]
  ring

theorem high_inverse (T r z : ℝ) (ht : r^2 < T^2)
    (h : T^2 < 2*r^2) (hz : 4*r^2*z = 4*r^2-T^2) :
    1/2 < z ∧ decode z = r^2/T^2 := by
  have hp : 0 < T^2 := lt_of_le_of_lt (sq_nonneg _) ht
  have hl : 1/2 < z := by
    by_contra! hf
    linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg r),hz,h]
  have hn : 4*(1-z) ≠ 0 := by
    intro hh
    have he := congrArg (fun t : ℝ => t*r^2) hh
    linarith only [he,hz,hp]
  refine ⟨hl,?_⟩
  rw [decode, ite_eq_right (not_le.mpr hl)]
  exact (div_eq_div_iff hn hp.ne').mpr (by linarith only [hz])

/-- There exist genuine optimizing configurations, and their two scores
recover squared speed without a spatial unit. -/
theorem recover (T r : ℝ) (ht : r^2 < T^2) :
    ∃ u w, Best (1/4) T r u ∧ Best (1/2) T r w ∧
      0 < w^2 ∧ decode (u^2/w^2) = r^2/T^2 := by
  obtain ⟨w,hw,he⟩ := midpoint T r ht
  have hp : 0 < w^2 := by linarith only [ht,he]
  by_cases h : 2*r^2 ≤ T^2
  · obtain ⟨u,hu,hf⟩ := early T r h
    refine ⟨u,w,hu,hw,hp,(low_inverse T r _ ht h ?_).2⟩
    have ev := div_mul_cancel₀ (u^2) hp.ne'
    have hh := congrArg (fun x : ℝ => (u^2/w^2)*x) he
    linarith only [ev,hh,hf]
  · obtain ⟨u,hu,hf⟩ := late T r (lt_of_not_ge h) ht
    refine ⟨u,w,hu,hw,hp,(high_inverse T r _ ht (lt_of_not_ge h) ?_).2⟩
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
    have hh := congrArg (fun x : ℝ => (4*r^2-T^2)*x) he
    linarith only [hh,hf]

theorem any_best {T r u w : ℝ} (ht : r^2 < T^2)
    (hu : Best (1/4) T r u) (hw : Best (1/2) T r w) :
    decode (u^2/w^2) = r^2/T^2 := by
  obtain ⟨x,y,hx,hy,_,he⟩ := recover T r ht
  rwa [le_antisymm (hu.2 x hx.1) (hx.2 u hu.1),le_antisymm (hw.2 y hy.1) (hy.2 w hw.1)] at he

end ATGSR.Slices
