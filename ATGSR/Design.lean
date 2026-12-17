import ATGSR.Slices

/-!
# Response of an arbitrary first-half slice

The design parameter A encodes the sampling time s = (1-A)/2.
The input B is squared speed in units of the squared signal speed.
-/

namespace ATGSR.Design
open ATGSR.Slices

noncomputable def response (A B : ℝ) : ℝ :=
  if B ≤ A then (1-A)^2/(1-B) else 1-A^2/B

/-- The smaller ball has a feasible transverse equator at its own center. -/
theorem first_branch (T r A : ℝ) (ha : 0 < A) (hb : A < 1) (h : r^2 ≤ A*T^2) :
    ∃ u, Best ((1-A)/2) T r u ∧ 4*u^2 = 27*(((1-A)/2)^2*T^2) := by
  apply sharp (k:=0)
  · linarith
  · linarith
  · norm_num
  · norm_num
  · positivity
  · unfold rad
    ring
  · simp
  · linarith only [h]

/-- When the first equator no longer fits, the sharp transverse circle lies
on both boundaries. -/
theorem second_branch (T r A : ℝ) (ht : r^2 < T^2) (ha : 0 < A) (hb : A < 1)
    (h : A*T^2 < r^2) :
    ∃ u, Best ((1-A)/2) T r u ∧ 16*r^2*u^2 = 27*(T^2-r^2)*(r^2-A^2*T^2) := by
  have hT : 0 < T^2 := lt_of_le_of_lt (sq_nonneg _) ht
  have hA := mul_pos ha hT
  have hpos := lt_trans hA h
  let k := (r^2-A*T^2)/(2*r^2)
  have hden : 0 < 2*r^2 := by linarith
  have rel : k*(2*r^2) = r^2-A*T^2 := div_mul_cancel₀ _ hden.ne'
  have hk : 0 ≤ k := div_nonneg (by linarith) hden.le
  have hk' : k ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  let U := ((1-A)/2)^2*T^2 - k^2*r^2
  have idn : 4*r^2*U = (T^2-r^2)*(r^2-A^2*T^2) := by
    unfold U
    linarith only [congrArg (fun x : ℝ => x^2) rel]
  have hu : 0 ≤ U := by
    have hs : 0 < r^2-A^2*T^2 := by
      linarith only [h,mul_pos (sub_pos.mpr hb) hA]
    have e := mul_pos (sub_pos.mpr ht) hs
    by_contra! hh
    have f := mul_neg_of_pos_of_neg (show 0 < 4*r^2 by linarith) hh
    linarith only [idn,e,f]
  have hrad : rad ((1-A)/2) k T r = U := by
    unfold rad U
    linarith only [congrArg (fun x : ℝ => k*x) rel]
  obtain ⟨u,hu',he⟩ := sharp (s:=(1-A)/2) (by linarith) (by linarith) hk hk' hu hrad
    (by unfold U; linarith) (by unfold U; linarith only [rel])
  refine ⟨u,hu',?_⟩
  linarith only [idn,congrArg (fun x : ℝ => 4*r^2*x) he]

/-- The response is the ratio of squared scores of two attained optima. -/
theorem measurement (T r A : ℝ) (ht : r^2 < T^2) (ha : 0 < A) (hb : A < 1) :
    ∃ u w, Best ((1-A)/2) T r u ∧ Best (1/2) T r w ∧
      0 < w^2 ∧ u^2/w^2 = response A (r^2/T^2) := by
  have hT : 0 < T^2 := lt_of_le_of_lt (sq_nonneg _) ht
  obtain ⟨w,hw,he⟩ := midpoint T r ht
  have hp : 0 < w^2 := by linarith only [ht,he]
  by_cases h : r^2/T^2 ≤ A
  · obtain ⟨u,hu,hf⟩ := first_branch T r A ha hb ((div_le_iff₀ hT).mp h)
    refine ⟨u,w,hu,hw,hp,?_⟩
    rw [response,ite_eq_left h]
    have hd : 0 < 1-r^2/T^2 := by linarith only [h,hb]
    apply (div_eq_div_iff hp.ne' hd.ne').mpr
    apply mul_right_cancel₀ hT.ne'
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hT.ne']
    linarith only [congrArg (fun x : ℝ => x*(T^2-r^2)) hf,
      congrArg (fun x : ℝ => x*((1-A)^2*T^2)) he]
  · have hB := lt_of_not_ge h
    obtain ⟨u,hu,hf⟩ := second_branch T r A ht ha hb ((lt_div_iff₀ hT).mp hB)
    refine ⟨u,w,hu,hw,hp,?_⟩
    rw [response,ite_eq_right h]
    have hd : A^2/(r^2/T^2)*r^2 = A^2*T^2 := by
      have hh : A^2/(r^2/T^2)*(r^2/T^2)*T^2 = A^2*T^2 := congrArg (fun x : ℝ => x*T^2)
        (div_mul_cancel₀ (A^2) (lt_trans ha hB).ne')
      rwa [mul_assoc,div_mul_cancel₀ _ hT.ne'] at hh
    have hr := lt_trans (mul_pos ha hT) ((lt_div_iff₀ hT).mp hB)
    apply (div_eq_iff hp.ne').mpr
    apply mul_right_cancel₀ hr.ne'
    linarith only [hf,congrArg (fun x : ℝ => x*(r^2-A^2*T^2)) he,
      congrArg (fun x : ℝ => x*w^2) hd]

end ATGSR.Design
