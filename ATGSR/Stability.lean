import ATGSR.ThreeSites

/-!
# Stability of the three-relay optimum

The price is the semiperimeter. The deficit here is four times the difference
between the squared optimal price and the squared actual price. Points use
the centered coordinates of SpecialRelativity.fits.
-/
open SpecialRelativity
namespace ATGSR.Stability

def sumPoint (p q h : Point) : Point :=
  ⟨p.x + q.x + h.x, p.y + q.y + h.y, p.z + q.z + h.z⟩

def slack (p : Point) (s Q : ℝ) : ℝ := s*(1-s)*Q - norm2 p

def shape (a b c : ℝ) : ℝ := (a-b)^2 + (b-c)^2 + (c-a)^2

noncomputable def deficit (Q W : ℝ) : ℝ := 27*Q/4 - 4*W^2

/-- The exact decomposition is algebraic and does not require feasibility. -/
theorem decomposition (p q h : Point) (s Q a b c W : ℝ)
    (ha : a^2 = dist2 p q) (hb : b^2 = dist2 q h) (hc : c^2 = dist2 h p)
    (hw : W = (a+b+c)/2) :
    deficit Q W =
      27*(s-1/2)^2*Q + 9*(slack p s Q + slack q s Q + slack h s Q) +
      3*norm2 (sumPoint p q h) + shape a b c := by
  rw [hw]
  unfold deficit slack shape norm2 sumPoint
  unfold dist2 at ha hb hc
  dsimp
  linarith only [ha,hb,hc]

/-- The radial slack equals the weighted sum of the two ball slacks. -/
theorem slack_identity (p : Point) (s T r : ℝ) :
    slack p s (T^2-r^2) =
      (1-s)*(s^2*T^2 - ((p.x+s*r)^2 + p.y^2 + p.z^2)) +
      s*((1-s)^2*T^2 - ((p.x+(s-1)*r)^2 + p.y^2 + p.z^2)) := by
  unfold slack norm2
  ring

theorem slack_nonneg (p : Point) (s T r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : fits p s T r) : 0 ≤ slack p s (T^2-r^2) := by
  rw [slack_identity]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hp.1))
    (mul_nonneg hs (sub_nonneg.mpr hp.2))

/-- Each of the six contributions before multiplication by positive constants
is nonnegative. -/
theorem nonnegative_parts (p q h : Point) (s T r a b c : ℝ)
    (hQ : 0 ≤ T^2-r^2) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : fits p s T r) (hq : fits q s T r) (hh : fits h s T r) :
    0 ≤ (s-1/2)^2*(T^2-r^2) ∧
    0 ≤ slack p s (T^2-r^2) ∧ 0 ≤ slack q s (T^2-r^2) ∧
    0 ≤ slack h s (T^2-r^2) ∧ 0 ≤ norm2 (sumPoint p q h) ∧
    0 ≤ shape a b c := by
  exact ⟨mul_nonneg (sq_nonneg _) hQ, slack_nonneg p s T r hs hs' hp,
    slack_nonneg q s T r hs hs' hq, slack_nonneg h s T r hs hs' hh,
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)⟩

/-- A single measured price controls slice time, total radial slack,
squared displacement of the sum from zero, and squared side differences. -/
theorem component_bounds (p q h : Point) (s T r a b c W : ℝ)
    (hQ : 0 ≤ T^2-r^2) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : fits p s T r) (hq : fits q s T r) (hh : fits h s T r)
    (ha : a^2 = dist2 p q) (hb : b^2 = dist2 q h) (hc : c^2 = dist2 h p)
    (hw : W = (a+b+c)/2) :
    27*(s-1/2)^2*(T^2-r^2) ≤ deficit (T^2-r^2) W ∧
    9*(slack p s (T^2-r^2) + slack q s (T^2-r^2) + slack h s (T^2-r^2)) ≤
      deficit (T^2-r^2) W ∧
    3*norm2 (sumPoint p q h) ≤ deficit (T^2-r^2) W ∧
    shape a b c ≤ deficit (T^2-r^2) W := by
  obtain ⟨ht,h1,h2,h3,h4,h5⟩ := nonnegative_parts p q h s T r a b c hQ hs hs' hp hq hh
  have hd := decomposition p q h s (T^2-r^2) a b c W ha hb hc hw
  refine ⟨?_,?_,?_,?_⟩
  all_goals linarith only [hd,ht,h1,h2,h3,h4,h5]

/-- Relative squared-price shortfall epsilon bounds the squared timing error
by epsilon/4, independent of velocity for a timelike interval. -/
theorem timing (p q h : Point) (s T r a b c W ε : ℝ)
    (hQ : 0 < T^2-r^2) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : fits p s T r) (hq : fits q s T r) (hh : fits h s T r)
    (ha : a^2 = dist2 p q) (hb : b^2 = dist2 q h) (hc : c^2 = dist2 h p)
    (hw : W = (a+b+c)/2) (hnear : (1-ε)*27*(T^2-r^2)/16 ≤ W^2) :
    (s-1/2)^2 ≤ ε/4 := by
  have ht := (component_bounds p q h s T r a b c W hQ.le hs hs' hp hq hh ha hb hc hw).1
  unfold deficit at ht
  by_contra hn
  have bad := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hQ
  linarith only [ht,hnear,bad]

end ATGSR.Stability

#print axioms ATGSR.Stability.decomposition
#print axioms ATGSR.Stability.slack_identity
#print axioms ATGSR.Stability.slack_nonneg
#print axioms ATGSR.Stability.nonnegative_parts
#print axioms ATGSR.Stability.component_bounds
#print axioms ATGSR.Stability.timing
