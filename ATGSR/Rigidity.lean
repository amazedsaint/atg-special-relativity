import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! Reconstruction from five anchors in signature (+,−,−,−).
The input comparisons need only involve the origin and four anchors. -/

noncomputable section
namespace ATGSR.Rigidity

abbrev E := Fin 4 → ℝ

def pair (x : E) : E →ₗ[ℝ] ℝ where
  toFun y := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' t y := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

def Q (x : E) := pair x x

theorem swap (x y : E) : pair x y = pair y x := by
  change x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 =
    y 0 * x 0 - y 1 * x 1 - y 2 * x 2 - y 3 * x 3
  ring

theorem separate (x y : E) (h : ∀ z, pair x z = pair y z) : x = y := by
  funext i
  have hi := h (fun j => if j = i then 1 else 0)
  fin_cases i <;> norm_num [pair] at hi ⊢ <;> linarith

theorem polar (x y : E) : 2 * pair x y = Q x + Q y - Q (x-y) := by
  unfold Q
  rw [map_sub, swap (x-y) x, swap (x-y) y, map_sub, map_sub, swap y x]
  ring

theorem pair_of_intervals {x y x' y' : E} (hx : Q x' = Q x)
    (hy : Q y' = Q y) (hxy : Q (x'-y') = Q (x-y)) :
    pair x' y' = pair x y := by
  linarith only [polar x y, polar x' y', hx, hy, hxy]

/-- Extend an inner-product identity on a basis to all vectors. -/
theorem extend_basis (B : Module.Basis (Fin 4) ℝ E) (L : E →ₗ[ℝ] E)
    (x y : E) (h : ∀ i, pair y (L (B i)) = pair x (B i)) :
    ∀ z, pair y (L z) = pair x z := by
  have he : (pair y).comp L = pair x := B.ext (fun i => h i)
  exact fun z => LinearMap.congr_fun he z

theorem gram (B : Module.Basis (Fin 4) ℝ E) (L : E →ₗ[ℝ] E)
    (h : ∀ i j, pair (L (B i)) (L (B j)) = pair (B i) (B j)) :
    ∀ x y, pair (L x) (L y) = pair x y := by
  intro x
  apply extend_basis B L
  intro i
  rw [swap, swap x (B i)]
  exact extend_basis B L (B i) (L (B i)) (h i) x

theorem onto (L : E →ₗ[ℝ] E) (h : ∀ x y, pair (L x) (L y) = pair x y) :
    Function.Bijective L := by
  have hi : Function.Injective L := by
    intro x y he
    exact separate x y (fun z => by rw [← h x z, ← h y z, he])
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := L)).mp hi⟩

/-- One base event and four other anchors give an affine Lorentz map on
every point whose five anchor intervals are preserved. No initial
linearity of F, or basis assumption for the image anchors, is required. -/
theorem five_anchors (F : E → E) (o : E) (B : Module.Basis (Fin 4) ℝ E)
    (h0 : ∀ i, Q (F (o+B i)-F o) = Q (B i))
    (h1 : ∀ i j, Q (F (o+B i)-F (o+B j)) = Q (B i-B j)) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x y, pair (L x) (L y) = pair x y) ∧
      ∀ p, Q (F p-F o) = Q (p-o) →
        (∀ i, Q (F p-F (o+B i)) = Q (p-(o+B i))) →
        F p = F o + L (p-o) := by
  let L := B.constr ℝ (fun i => F (o+B i)-F o)
  have hb : ∀ i, L (B i) = F (o+B i)-F o := by
    intro i
    simp [L]
  have hg : ∀ x y, pair (L x) (L y) = pair x y := by
    apply gram B L
    intro i j
    rw [hb, hb]
    apply pair_of_intervals (h0 i) (h0 j)
    rw [sub_sub_sub_cancel_right]
    exact h1 i j
  refine ⟨LinearEquiv.ofBijective L (onto L hg), hg, ?_⟩
  intro p hp hi
  have hz : ∀ z, pair (F p-F o) (L z) = pair (p-o) z := by
    apply extend_basis B L
    intro i
    rw [hb]
    apply pair_of_intervals hp (h0 i)
    rw [sub_sub_sub_cancel_right, sub_sub]
    exact hi i
  have he : F p-F o = L (p-o) := by
    apply separate
    intro y
    obtain ⟨z,rfl⟩ := (onto L hg).2 y
    rw [hz, hg]
  change F p = F o + L (p-o)
  exact (sub_eq_iff_eq_add'.mp he)

/-- A time shear of a coordinate basis. All nonzero differences among
the resulting five anchors have strictly positive squared interval. -/
def shear : E ≃ₗ[ℝ] E where
  toFun x i := if i = 0 then x 0 + 4*x 1 + 6*x 2 + 8*x 3 else x i
  invFun x i := if i = 0 then x 0 - 4*x 1 - 6*x 2 - 8*x 3 else x i
  left_inv x := by funext i; fin_cases i <;> norm_num; ring
  right_inv x := by funext i; fin_cases i <;> norm_num; ring
  map_add' x y := by funext i; fin_cases i <;> norm_num; ring
  map_smul' t x := by funext i; fin_cases i <;> norm_num; ring

def anchors := (Pi.basisFun ℝ (Fin 4)).map shear

theorem anchors_pos (i : Fin 4) : 0 < Q (anchors i) := by
  fin_cases i <;> norm_num [Q, pair, anchors, shear, Pi.basisFun_apply, Pi.single_apply]

set_option maxHeartbeats 1000000 in
theorem anchors_sep (i j : Fin 4) (h : i ≠ j) : 0 < Q (anchors i - anchors j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | norm_num [Q, pair, anchors, shear, Pi.basisFun_apply, Pi.single_apply]

theorem far (S : Set E) (hs : S.Finite) : ∃ o : E, ∀ p ∈ S, 0 < Q (p-o) := by
  let need : E → ℝ := fun x => 1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0
  obtain ⟨t, ht⟩ := (hs.image need).bddAbove
  refine ⟨(fun i => if i = 0 then -t else 0), ?_⟩
  intro p hp
  have ht' : need p ≤ t := ht (Set.mem_image_of_mem need hp)
  dsimp [need] at ht'
  norm_num [Q, pair]
  nlinarith only [ht', sq_nonneg (p 0 + t - 1/2)]

/-- Timelike equality alone extends to every pair. A common translated
frame of anchors is chosen separately for each target pair. -/
theorem extend_timelike (F : E → E)
    (h : ∀ x y, 0 < Q (x-y) → Q (F x-F y) = Q (x-y)) :
    ∀ p q, Q (F p-F q) = Q (p-q) := by
  intro p q
  let S := insert p (insert q
    (Set.range (fun i => p - anchors i) ∪ Set.range (fun i => q - anchors i)))
  have hs : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert q |>.insert p
  obtain ⟨o, ho⟩ := far S hs
  have h0 : ∀ i, Q (F (o+anchors i)-F o) = Q (anchors i) := by
    intro i
    have he := h (o+anchors i) o
    rw [add_sub_cancel_left] at he
    exact he (anchors_pos i)
  have h1 : ∀ i j, Q (F (o+anchors i)-F (o+anchors j)) = Q (anchors i-anchors j) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    have he := h (o+anchors i) (o+anchors j)
    rw [add_sub_add_left_eq_sub] at he
    exact he (anchors_sep i j hij)
  obtain ⟨L, hL, hF⟩ := five_anchors F o anchors h0 h1
  have hin : ∀ x, x ∈ S → (∀ i, x - anchors i ∈ S) → F x = F o + L (x-o) := by
    intro x hx hi
    apply hF x (h x o (ho _ hx))
    intro i
    apply h
    rw [add_comm, ← sub_sub]
    exact ho _ (hi i)
  have hp := hin p (by simp [S]) (fun i => by
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩)))
  have hq := hin q (by simp [S]) (fun i => by
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩)))
  rw [hp, hq, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  exact hL _ _

/-- Global flat-space chart rigidity. No continuity, injectivity, surjectivity,
or prior linearity of F is assumed. Orientation is not specified. -/
theorem global_rigidity (F : E → E)
    (h : ∀ x y, 0 < Q (x-y) → Q (F x-F y) = Q (x-y)) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x y, pair (L x) (L y) = pair x y) ∧
      ∀ p, F p = F 0 + L p := by
  have he := extend_timelike F h
  obtain ⟨L, hL, hF⟩ := five_anchors F 0 anchors
    (fun i => by simpa using he (0+anchors i) 0)
    (fun i j => by simpa using he (0+anchors i) (0+anchors j))
  refine ⟨L, hL, fun p => ?_⟩
  simpa using hF p (he p 0) (fun i => he p (0+anchors i))

end ATGSR.Rigidity

#print axioms ATGSR.Rigidity.five_anchors
#print axioms ATGSR.Rigidity.global_rigidity
