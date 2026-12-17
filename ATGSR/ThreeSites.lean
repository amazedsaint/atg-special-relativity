import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/- All quantities are real. T means c times elapsed coordinate time.
The propagation constraints and observer assumptions appear as hypotheses. -/
namespace SpecialRelativity

theorem diamond_radius (t T r y z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hD : 0 ≤ T^2-r^2)
    (hy : y ≤ t^2*T^2) (hz : z ≤ (1-t)^2*T^2) :
    (1-t)*y + t*z - t*(1-t)*r^2 ≤ (T^2-r^2)/4 := by
  have h1 := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_left hz ht
  have h3 := mul_nonneg (sq_nonneg (t - 1/2)) hD
  linarith only [h1, h2, h3]

theorem triangle_bound (a b c D : ℝ)
    (h : a^2+b^2+c^2 ≤ 9*D^2/4) :
    (a+b+c)^2 ≤ 27*D^2/4 := by
  linarith only [h, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem centroid_identity (x y z : ℝ) :
    (x-y)^2+(y-z)^2+(z-x)^2 = 3*(x^2+y^2+z^2) - (x+y+z)^2 := by ring

theorem rec_squared_distance (s x r : ℝ) :
    (1-s)*x^2 + s*(x-r)^2 - s*(1-s)*r^2 = (x-s*r)^2 := by ring

def stretch (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a*p.1,b*p.2)
def flip (p : ℝ × ℝ) : ℝ × ℝ := (p.2,p.1)

theorem reciprocal (a b : ℝ)
    (rev : ∀ p, flip (stretch a b (flip (stretch a b p))) = p) :
    a*b = 1 := by
  have h := congrArg Prod.snd (rev (1,1))
  simpa [flip, stretch] using h

theorem null_interval (a u v : ℝ) (ha : 0 < a) :
    u/a * (a*v) = u*v := by field_simp

theorem boost_interval (a T x y z : ℝ) (ha : 0 < a) :
    (((T+x)/a+a*(T-x))/2)^2 - (((T+x)/a-a*(T-x))/2)^2 - y^2-z^2
      = T^2-x^2-y^2-z^2 := by
  have h := null_interval a (T+x) (T-x) ha
  linarith only [h]

theorem dilation (T x Tp beta : ℝ) (hx : x = beta*T)
    (hi : Tp^2 = T^2-x^2) : Tp^2 = T^2*(1-beta^2) := by
  rw [hi,hx]
  ring

theorem cone_insufficient :
    (∀ u v : ℝ, (0 ≤ 2*u ∧ 0 ≤ 3*v) ↔ (0 ≤ u ∧ 0 ≤ v)) ∧
    (2:ℝ)*3 ≠ 1 := by
  constructor
  · intro u v
    constructor <;> rintro ⟨hu,hv⟩ <;> constructor <;> linarith
  · norm_num


/- Coordinates are centered on the line s ↦ (s*r,0,0) joining the two
endpoints. A simultaneous spatial triple shares the same s. Axes are
chosen so the endpoints' spatial separation lies along x. -/
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def norm2 (p : Point) := p.x^2 + p.y^2 + p.z^2

def dist2 (p q : Point) := (p.x-q.x)^2 + (p.y-q.y)^2 + (p.z-q.z)^2

def fits (p : Point) (s T r : ℝ) : Prop :=
  (p.x+s*r)^2 + p.y^2 + p.z^2 ≤ s^2*T^2 ∧
  (p.x+(s-1)*r)^2 + p.y^2 + p.z^2 ≤ (1-s)^2*T^2

def attainable (T r w : ℝ) : Prop :=
  ∃ (s : ℝ) (p q h : Point) (a b c : ℝ),
    0 ≤ s ∧ s ≤ 1 ∧ fits p s T r ∧ fits q s T r ∧ fits h s T r ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a^2 = dist2 p q ∧ b^2 = dist2 q h ∧ c^2 = dist2 h p ∧ w = (a+b+c)/2

theorem radius_3d (p : Point) (s T r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hD : 0 ≤ T^2-r^2) (hp : fits p s T r) : norm2 p ≤ (T^2-r^2)/4 := by
  have he := diamond_radius s T r _ _ hs hs' hD hp.1 hp.2
  unfold norm2
  linarith only [he]

theorem atg_upper (T r L w : ℝ) (hD : 0 ≤ T^2-r^2)
    (hL : 0 ≤ L) (hL2 : L^2 = 3*(T^2-r^2)/4) (hw : attainable T r w) :
    w ≤ 3*L/2 := by
  obtain ⟨s,p,q,h,a,b,c,hs,hs',hp,hq,hh,_,_,_,ha,hb,hc,hw'⟩ := hw
  have u := radius_3d p s T r hs hs' hD hp
  have v := radius_3d q s T r hs hs' hD hq
  have j := radius_3d h s T r hs hs' hD hh
  unfold norm2 at u v j
  unfold dist2 at ha hb hc
  have hbnd : a^2+b^2+c^2 ≤ 3*L^2 := by
    linarith only [u,v,j,ha,hb,hc,hL2,sq_nonneg (p.x+q.x+h.x),
      sq_nonneg (p.y+q.y+h.y),sq_nonneg (p.z+q.z+h.z)]
  by_contra hneg
  have hg : 3*L < a+b+c := by linarith only [hw',hneg]
  have hprod := mul_pos (sub_pos.mpr hg) (show 0 < a+b+c+3*L by linarith only [hg,hL])
  linarith only [hprod,hbnd,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

theorem atg_attained (T r D L : ℝ) (hD : D^2 = T^2-r^2)
    (hL : 0 ≤ L) (hL2 : L^2 = 3*D^2/4) : attainable T r (3*L/2) := by
  refine ⟨1/2,⟨0,D/2,0⟩,⟨0,-D/4,L/2⟩,⟨0,-D/4,-L/2⟩,L,L,L,?_,?_,?_,?_,?_,
    hL,hL,hL,?_,?_,?_,?_⟩
  all_goals try simp only [fits, dist2]
  all_goals try constructor
  all_goals linarith only [hD,hL2]

theorem atg_maximum (T r D L : ℝ) (hD : D^2 = T^2-r^2)
    (hL : 0 ≤ L) (hL2 : L^2 = 3*D^2/4) :
    attainable T r (3*L/2) ∧ ∀ w, attainable T r w → w ≤ 3*L/2 := by
  exact ⟨atg_attained T r D L hD hL hL2,
    fun w hw => atg_upper T r L w (by rw [← hD]; exact sq_nonneg _) hL
      (by rw [← hD]; exact hL2) hw⟩

end SpecialRelativity

#print axioms SpecialRelativity.diamond_radius
#print axioms SpecialRelativity.triangle_bound
#print axioms SpecialRelativity.centroid_identity
#print axioms SpecialRelativity.rec_squared_distance
#print axioms SpecialRelativity.reciprocal
#print axioms SpecialRelativity.null_interval
#print axioms SpecialRelativity.boost_interval
#print axioms SpecialRelativity.dilation
#print axioms SpecialRelativity.cone_insufficient
#print axioms SpecialRelativity.radius_3d
#print axioms SpecialRelativity.atg_upper
#print axioms SpecialRelativity.atg_attained
#print axioms SpecialRelativity.atg_maximum
