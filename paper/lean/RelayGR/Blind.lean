import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four spatial observer families can miss nonzero curvature

The covector for a frame of velocity v is x ↦ x₀ - v·x_spatial.
It equals one on the original time axis t and its kernel is the
observer's spatial hyperplane. No Lorentz inequalities are needed
in this algebraic step. For fewer distinct frames, complete the list
with extra distinct frames before applying the obstruction.
-/

noncomputable section
namespace ATGGR.Blind

abbrev V := Fin 4 → ℝ
abbrev Cov := V →ₗ[ℝ] ℝ
abbrev Tensor := V → V → V → V → ℝ

/-- Linearity in the first slot suffices given both pair symmetries. -/
def Algebraic (R : Tensor) : Prop :=
  (∀ x y z w, R x y z w = -R y x z w) ∧
  (∀ x y z w, R x y z w = R z w x y) ∧
  (∀ x y z w, R x y z w + R y z x w + R z x y w = 0) ∧
  (∀ x h y z w, R (x+h) y z w = R x y z w + R h y z w) ∧
  (∀ (k : ℝ) x y z w, R (k • x) y z w = k * R x y z w)

def invisible (R : Tensor) (a : Cov) : Prop :=
  ∀ x y, a x = 0 → a y = 0 → R x y x y = 0

def wedge (a b : Cov) (x y : V) : ℝ := a x * b y - b x * a y

def pairProduct (a b c d : Cov) (x y z w : V) : ℝ :=
  (wedge a b x y * wedge c d z w + wedge c d x y * wedge a b z w)/2

def hidden (a b c d : Cov) (x y z w : V) : ℝ :=
  (2 * pairProduct a b c d x y z w - pairProduct a b c d y z x w -
      pairProduct a b c d z x y w)/3

set_option maxHeartbeats 2500000 in
theorem symmetries (a b c d : Cov) : Algebraic (hidden a b c d) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    intros
    simp only [hidden, pairProduct, wedge, map_add, map_smul, smul_eq_mul]
    ring

theorem sectional (a b c d : Cov) (x y : V) :
    hidden a b c d x y x y = wedge a b x y * wedge c d x y := by
  unfold hidden pairProduct wedge
  ring

theorem invisible_all (a b c d : Cov) :
    invisible (hidden a b c d) a ∧ invisible (hidden a b c d) b ∧
    invisible (hidden a b c d) c ∧ invisible (hidden a b c d) d := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro x y hx hy
    simp [sectional, wedge, hx, hy]

theorem distinguish {a b : Cov} (h : a ≠ b) : ∃ x, a x ≠ b x := by
  by_contra hn
  apply h
  apply LinearMap.ext
  intro x
  by_contra he
  exact hn ⟨x,he⟩

theorem both {a b c d : Cov} (h : a ≠ b) (g : c ≠ d) :
    ∃ y, a y ≠ b y ∧ c y ≠ d y := by
  obtain ⟨x,hx⟩ := distinguish h
  obtain ⟨y,hy⟩ := distinguish g
  by_cases hc : c x = d x
  · by_cases ha : a y = b y
    · exact ⟨x+y, by rw [map_add,map_add,ha]; exact fun e => hx (add_right_cancel e),
        by rw [map_add,map_add,hc]; exact fun e => hy (add_left_cancel e)⟩
    · exact ⟨y,ha,hy⟩
  · exact ⟨x,hx,hc⟩

theorem four_frames (a b c d : Cov) (t : V)
    (ha : a t = 1) (hb : b t = 1) (hc : c t = 1) (hd : d t = 1)
    (h : a ≠ b) (g : c ≠ d) :
    ∃ R : Tensor, Algebraic R ∧ (∃ y, R t y t y ≠ 0) ∧
      invisible R a ∧ invisible R b ∧ invisible R c ∧ invisible R d := by
  obtain ⟨y,h₁,h₂⟩ := both h g
  refine ⟨hidden a b c d, symmetries a b c d, ⟨y,?_⟩, invisible_all a b c d⟩
  rw [sectional]
  simp only [wedge,ha,hb,hc,hd,one_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h₁)) (sub_ne_zero.mpr (Ne.symm h₂))

/-- Restriction of the three complementary products to the fifth
hyperplane, after multiplying the sectional numerator by its last
covector component and removing the common factor two. -/
def restricted (A B C a b c x y z : ℝ) :=
  A*x*(a*y+b*z) + B*y*(-a*x+c*z) + C*z*(-b*x-c*y)

theorem fifth (A B C a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (bianchi : A+B+C = 0) (blind : ∀ x y z : ℝ, restricted A B C a b c x y z = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have ab : a*(A-B) = 0 := by
    rw [← blind 1 1 0]
    unfold restricted
    ring
  have ac : b*(A-C) = 0 := by
    rw [← blind 1 0 1]
    unfold restricted
    ring
  have e₁ := (mul_eq_zero.mp ab).resolve_left ha
  have e₂ := (mul_eq_zero.mp ac).resolve_left hb
  exact ⟨by linarith,by linarith,by linarith⟩

end ATGGR.Blind
