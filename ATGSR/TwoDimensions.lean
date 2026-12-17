import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# A two-dimensional obstruction

Coordinates are centered at (s r, 0) on a common time slice s. The two endpoints
are at spatial positions (0, 0) and (r, 0). T denotes c times the elapsed time.
The signs of r and the transverse coordinate y are unrestricted.
-/
namespace ATGSR.TwoDimensions

structure Point where
  x : ℝ
  y : ℝ

def norm2 (p : Point) : ℝ := p.x^2 + p.y^2

def dist2 (p q : Point) : ℝ := (p.x-q.x)^2 + (p.y-q.y)^2

def fits (p : Point) (s T r : ℝ) : Prop :=
  (p.x+s*r)^2 + p.y^2 ≤ s^2*T^2 ∧
  (p.x+(s-1)*r)^2 + p.y^2 ≤ (1-s)^2*T^2

def attainable (T r w : ℝ) : Prop :=
  ∃ (s : ℝ) (p q h : Point) (a b c : ℝ),
    0 ≤ s ∧ s ≤ 1 ∧ fits p s T r ∧ fits q s T r ∧ fits h s T r ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a^2 = dist2 p q ∧ b^2 = dist2 q h ∧ c^2 = dist2 h p ∧ w = (a+b+c)/2

/-- An exact loss term away from the halfway slice. -/
theorem slice_radius (p : Point) (s T r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : fits p s T r) :
    norm2 p + (s-1/2)^2*(T^2-r^2) ≤ (T^2-r^2)/4 := by
  have h1 := mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.mpr hs')
  have h2 := mul_le_mul_of_nonneg_left hp.2 hs
  unfold norm2
  linarith only [h1,h2]

/-- At the maximal radius and nonzero displacement a relay must be transverse. -/
theorem transverse (p : Point) (s T r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hD : 0 < T^2-r^2) (hr : r ≠ 0) (hp : fits p s T r)
    (h : norm2 p = (T^2-r^2)/4) : s = 1/2 ∧ p.x = 0 := by
  have hh : s = 1/2 := by
    by_contra hn
    have hg := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hD
    linarith only [hg,h,slice_radius p s T r hs hs' hp]
  refine ⟨hh, ?_⟩
  rw [hh] at hp
  unfold norm2 at h
  have hx : p.x * r = 0 := by linarith only [hp.1,hp.2,h]
  exact (mul_eq_zero.mp hx).resolve_right hr

/-- Three nonzero signed copies of a common length cannot balance on one line. -/
theorem odd_obstruction (x y z k : ℝ) (hk : 0 < k)
    (hx : x^2 = k) (hy : y^2 = k) (hz : z^2 = k) (hs : x+y+z = 0) : False := by
  have hprod : (x-y)*(x+y) = 0 := by linarith only [hx,hy]
  rcases mul_eq_zero.mp hprod with e | e
  · have he : z = -2*x := by linarith only [hs,e]
    rw [he] at hz
    linarith only [hk,hx,hz]
  · have he : z = 0 := by linarith only [hs,e]
    rw [he] at hz
    linarith only [hk,hz]

/-- No feasible planar triple achieves the 3D price 3L/2, where L is the
side length of the maximizing equilateral triangle in three spatial dimensions.
Strict timelike separation and nonzero displacement are both essential. -/
theorem strict_bound (T r L w : ℝ) (hD : 0 < T^2-r^2) (hr : r ≠ 0)
    (hL : 0 ≤ L) (hL2 : L^2 = 3*(T^2-r^2)/4) (hw : attainable T r w) :
    w < 3*L/2 := by
  obtain ⟨s,p,q,h,a,b,c,hs,hs',hp,hq,hh,_,_,_,ha,hb,hc,hw'⟩ := hw
  by_contra hneg
  have hg : 3*L ≤ a+b+c := by linarith only [hw',hneg]
  have hprod := mul_nonneg (sub_nonneg.mpr hg)
    (show 0 ≤ a+b+c+3*L by linarith only [hg,hL])
  have hsum : 9*(T^2-r^2)/4 ≤ a^2+b^2+c^2 := by
    linarith only [hprod,hL2,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have hcent : 9*(T^2-r^2)/4 + (p.y+q.y+h.y)^2 ≤
      3*(norm2 p + norm2 q + norm2 h) := by
    unfold norm2
    unfold dist2 at ha hb hc
    linarith only [hsum,ha,hb,hc,sq_nonneg (p.x+q.x+h.x)]
  have loss := mul_nonneg (sq_nonneg (s-1/2)) hD.le
  have rp := slice_radius p s T r hs hs' hp
  have rq := slice_radius q s T r hs hs' hq
  have rh := slice_radius h s T r hs hs' hh
  have hsy : p.y+q.y+h.y = 0 := by
    by_contra hn
    linarith only [loss,rp,rq,rh,hcent,sq_pos_of_ne_zero hn]
  have hy (u : Point) (hu : fits u s T r) (hu' : norm2 u = (T^2-r^2)/4) :
      u.y^2 = (T^2-r^2)/4 := by
    have hux := (transverse u s T r hs hs' hD hr hu hu').2
    unfold norm2 at hu'
    rw [hux] at hu'
    linarith only [hu']
  apply odd_obstruction p.y q.y h.y ((T^2-r^2)/4) (by linarith only [hD])
    (hy p hp ?_) (hy q hq ?_) (hy h hh ?_) hsy
  all_goals linarith only [loss,rp,rq,rh,hcent,sq_nonneg (p.y+q.y+h.y)]

end ATGSR.TwoDimensions

#print axioms ATGSR.TwoDimensions.slice_radius
#print axioms ATGSR.TwoDimensions.transverse
#print axioms ATGSR.TwoDimensions.odd_obstruction
#print axioms ATGSR.TwoDimensions.strict_bound
