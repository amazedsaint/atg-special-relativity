import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/- Algebraic calibration of a causal-diamond model.
Use c = 1 or scale time to length, and measure v in units of c. -/
namespace SpecialRelativity

theorem equal_counts (rho k Q P : ℝ) (hr : 0 < rho) (hk : 0 < k)
    (hq : 0 ≤ Q) (hp : 0 ≤ P) (heq : rho*k*Q^2 = rho*k*P^2) : Q = P := by
  have hs := mul_left_cancel₀ (ne_of_gt (mul_pos hr hk)) heq
  rcases lt_trichotomy Q P with h|h|h
  · have hprod := mul_pos (sub_pos.mpr h) (show 0 < P+Q by linarith)
    linarith only [hprod,hs]
  · exact h
  · have hprod := mul_pos (sub_pos.mpr h) (show 0 < Q+P by linarith)
    linarith only [hprod,hs]

theorem quartic_price (rho k Q W I : ℝ)
    (hw : W^2 = 27*Q/16) (hi : I = rho*k*Q^2) :
    I = rho*k*(16/27)^2*W^4 := by
  have hq : Q = 16/27*W^2 := by linarith only [hw]
  rw [hi,hq]
  ring

theorem explicit_boost (t x v gamma : ℝ)
    (hg : gamma^2*(1-v^2) = 1) :
    (gamma*(t-v*x))^2 - (gamma*(x-v*t))^2 = t^2-x^2 := by
  calc
    _ = gamma^2*(1-v^2)*(t^2-x^2) := by ring
    _ = _ := by rw [hg,one_mul]

end SpecialRelativity

#print axioms SpecialRelativity.equal_counts
#print axioms SpecialRelativity.quartic_price
#print axioms SpecialRelativity.explicit_boost
