import ATGSR.Design

/-!
# Inverse stability of the two-slice measurement

The response is a ratio of squared optimal scores. Its argument is
squared speed in units of the propagation rate.
-/

namespace ATGSR.Condition
open ATGSR.Design

theorem reciprocal_bound {c p q : ℝ} (hc : 0 ≤ c)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1) :
    c * (q-p) ≤ c/p - c/q := by
  have hq' := hp.trans_le hpq
  have hprod : p*q ≤ 1 := by
    calc
      p*q ≤ 1*q := mul_le_mul_of_nonneg_right (hpq.trans hq) hq'.le
      _ ≤ 1 := by rw [one_mul]; exact hq
  have he : (c/p - c/q)*(p*q) = c*(q-p) := by
    calc
      _ = (c/p*p)*q - (c/q*q)*p := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq'.ne', mul_sub]
  apply le_of_mul_le_mul_right _ (mul_pos hp hq')
  rw [he]
  exact mul_le_of_le_one_right (mul_nonneg hc (sub_nonneg.mpr hpq)) hprod

theorem low {A x y : ℝ} (hb : A < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ A) :
    min ((1-A)^2) (A^2) * (y-x) ≤ response A y - response A x := by
  rw [response, ite_eq_left hy, response, ite_eq_left (hxy.trans hy)]
  have h := reciprocal_bound (sq_nonneg (1-A))
    (sub_pos.mpr (hy.trans_lt hb)) (sub_le_sub_left hxy 1) (sub_le_self 1 hx)
  rw [show 1-x-(1-y) = y-x by ring] at h
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hxy)).trans h

/-- At the threshold the two rational expressions agree. -/
theorem high_response {A x : ℝ} (ha : 0 < A) (hb : A < 1) (hx : A ≤ x) :
    response A x = 1-A^2/x := by
  rcases hx.eq_or_lt with e | h
  · subst x
    rw [response, ite_eq_left le_rfl, pow_two, pow_two,
      mul_div_cancel_right₀ _ (sub_pos.mpr hb).ne', mul_div_cancel_right₀ _ ha.ne']
  · rw [response, ite_eq_right (not_le.mpr h)]

theorem high {A x y : ℝ} (ha : 0 < A) (hb : A < 1)
    (hx : A ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    min ((1-A)^2) (A^2) * (y-x) ≤ response A y - response A x := by
  rw [high_response ha hb (hx.trans hxy), high_response ha hb hx]
  have h := reciprocal_bound (sq_nonneg A) (ha.trans_le hx) hxy hy.le
  have e := mul_le_mul_of_nonneg_right (min_le_right ((1-A)^2) (A^2)) (sub_nonneg.mpr hxy)
  linarith only [h,e]

/-- Global lower bound on secant slopes, including secants across the switch. -/
theorem lower {A x y : ℝ} (ha : 0 < A) (hb : A < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    min ((1-A)^2) (A^2) * (y-x) ≤ response A y - response A x := by
  rcases le_total y A with h | h
  · exact low hb hx hxy h
  rcases le_total A x with k | k
  · exact high ha hb k hxy hy
  have h₁ := low hb hx k le_rfl
  have h₂ := high ha hb le_rfl h hy
  linarith only [h₁,h₂]

theorem quarter {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    y-x ≤ 4*(response (1/2) y - response (1/2) x) := by
  have h := lower (A := 1/2) (by norm_num) (by norm_num) hx hxy hy
  rw [show min ((1-(1:ℝ)/2)^2) ((1/2)^2) = 1/4 by norm_num] at h
  linarith only [h]

end ATGSR.Condition
