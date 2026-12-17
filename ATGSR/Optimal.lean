import ATGSR.Design
import ATGSR.Condition
import Mathlib.Tactic.FieldSimp

/-!
# Sharp upper bounds on the uniform slope

We use finite pairs strictly inside the allowed speed range near the
upper endpoint, so the argument does not assume a measurement at B=1.
-/
namespace ATGSR.Optimal
open ATGSR.Design

def Lower (A k : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → k*(y-x) ≤ response A y - response A x

theorem low_cap {A k : ℝ} (ha : 0 < A) (hb : A < 1) (h : Lower A k) :
    k ≤ (1-A)^2 := by
  by_contra! he
  have hk : 0 < k := lt_of_le_of_lt (sq_nonneg _) he
  let d := min A ((k-(1-A)^2)/(2*k))
  have hd : 0 < d := lt_min ha (div_pos (sub_pos.mpr he) (by positivity))
  have he1 : d ≤ A := min_le_left _ _
  have he2 : d * (2*k) ≤ k-(1-A)^2 :=
    (le_div_iff₀ (by positivity : 0 < 2*k)).mp (min_le_right _ _)
  have hp : 0 < 1-d := sub_pos.mpr (lt_of_le_of_lt he1 hb)
  have hg := h 0 d le_rfl hd.le (lt_of_le_of_lt he1 hb)
  rw [response, ite_eq_left he1, response, ite_eq_left ha.le, sub_zero, sub_zero, div_one] at hg
  have hn := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hg)
  have hj : k*(1-d) ≤ (1-A)^2 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hn]
  linarith only [he2,he,hj]

theorem high_cap {A k : ℝ} (ha : 0 < A) (hb : A < 1) (h : Lower A k) :
    k ≤ A^2 := by
  by_contra! he
  have hk : 0 < k := lt_of_le_of_lt (sq_nonneg _) he
  let d := min ((1-A)/3) ((k-A^2)/(4*k))
  have hd : 0 < d := lt_min (by linarith) (div_pos (sub_pos.mpr he) (by positivity))
  have he1 : d ≤ (1-A)/3 := min_le_left _ _
  have he2 : d * (4*k) ≤ k-A^2 :=
    (le_div_iff₀ (by positivity : 0 < 4*k)).mp (min_le_right _ _)
  let x := 1-2*d
  let y := 1-d
  have hx : A < x := by unfold x; linarith only [hb,he1]
  have hy : x < y := by unfold x y; linarith only [hd]
  have hp := ha.trans hx
  have hq := hp.trans hy
  have hg := h x y hp.le hy.le (by unfold y; linarith only [hd])
  rw [response, ite_eq_right (not_le.mpr (hx.trans hy)), response, ite_eq_right (not_le.mpr hx)] at hg
  have hf : 1-A^2/y-(1-A^2/x) = A^2*(y-x)/(x*y) := by
    field_simp
    ring
  rw [hf] at hg
  have hn := (le_div_iff₀ (mul_pos hp hq)).mp hg
  have hj : k*(x*y) ≤ A^2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hy)
    linarith only [hn]
  unfold x y at hj
  linarith only [he2,he,hj,mul_nonneg hk.le (sq_nonneg d)]

theorem upper {A k : ℝ} (ha : 0 < A) (hb : A < 1) (h : Lower A k) :
    k ≤ min ((1-A)^2) (A^2) :=
  le_min (low_cap ha hb h) (high_cap ha hb h)

/-- No other earlier slice can guarantee the quarter slice's slope. -/
theorem unique {A : ℝ} (ha : 0 < A) (hb : A < 1) (h : Lower A (1/4)) :
    A = 1/2 := by
  have hl := low_cap ha hb h
  have hu := high_cap ha hb h
  rcases lt_trichotomy A (1/2) with h1|h1|h1
  · linarith only [hu, mul_pos (sub_pos.mpr h1) (by linarith only [ha] : 0 < 1/2+A)]
  · exact h1
  · linarith only [hl, mul_pos (sub_pos.mpr h1) (by linarith only [hb] : 0 < 3/2-A)]


theorem sharp {A k : ℝ} (ha : 0 < A) (hb : A < 1) :
    Lower A k ↔ k ≤ min ((1-A)^2) (A^2) := by
  refine ⟨upper ha hb, ?_⟩
  intro h x y hx hxy hy
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy)).trans
    (Condition.lower ha hb hx hxy hy)

/-- A uniform inverse condition number for absolute changes of squared speed
and of the ratio of squared optima, ordered by the input speed. -/
def InverseBound (A K : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → y-x ≤ K*(response A y - response A x)

theorem inverse_iff {A K : ℝ} (ha : 0 < A) (hb : A < 1) (hk : 0 < K) :
    InverseBound A K ↔ 1/K ≤ min ((1-A)^2) (A^2) := by
  rw [← sharp ha hb]
  have aux : ∀ u v : ℝ, u ≤ K*v ↔ 1/K*u ≤ v := by
    intro u v
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hk,mul_comm v]
  exact ⟨fun h x y hx hxy hy => (aux _ _).mp (h x y hx hxy hy),
    fun h x y hx hxy hy => (aux _ _).mpr (h x y hx hxy hy)⟩

theorem minimax {A K : ℝ} (ha : 0 < A) (hb : A < 1) (hk : 0 < K)
    (h : InverseBound A K) : 4 ≤ K := by
  have h1 := (inverse_iff ha hb hk).mp h
  have h2 : min ((1-A)^2) (A^2) ≤ 1/4 := by
    rcases le_total A (1/2) with he|he
    · apply min_le_of_right_le
      linarith only [mul_nonneg (sub_nonneg.mpr he) (by linarith only [ha] : 0 ≤ 1/2+A)]
    · apply min_le_of_left_le
      linarith only [mul_nonneg (sub_nonneg.mpr he) (by linarith only [hb] : 0 ≤ 3/2-A)]
  linarith only [(div_le_iff₀ hk).mp (h1.trans h2)]

theorem equality {A : ℝ} (ha : 0 < A) (hb : A < 1) :
    InverseBound A 4 ↔ A = 1/2 := by
  constructor
  · intro h
    exact unique ha hb ((sharp ha hb).mpr ((inverse_iff ha hb (by norm_num : (0:ℝ)<4)).mp h))
  · intro h
    subst A
    exact fun _ _ hx hxy hy => Condition.quarter hx hxy hy

theorem unique_time {s : ℝ} (hs : 0 < s) (he : s < 1/2) :
    InverseBound (1-2*s) 4 ↔ s = 1/4 := by
  rw [equality (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

end ATGSR.Optimal
