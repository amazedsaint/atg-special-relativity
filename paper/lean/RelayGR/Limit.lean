import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The normal-coordinate expansion is input to this file.
For a length scale t, x and y are radial distances divided by t,
and d is spatial geodesic side length divided by (sqrt 3 * t).
The limit is along an arbitrary positive sequence of probe sizes.
-/
noncomputable section
open Filter Topology
namespace ATGGR.Limit

abbrev Read := ℕ → ℝ

def side (x y d t : Read) (K : ℝ) : Prop :=
  Tendsto d atTop (𝓝 1) ∧
  Tendsto (fun i => (x i - y i) / t i) atTop (𝓝 0) ∧
  Tendsto (fun i => ((x i^2 + x i*y i + y i^2)/3 - d i^2)/t i^2)
    atTop (𝓝 (K/12))

theorem chord {x y d t : Read} {K : ℝ}
    (hx : Tendsto x atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 1))
    (h : side x y d t K) :
    Tendsto (fun i => ((x i + y i)/2 - d i)/t i^2) atTop (𝓝 (K/24)) := by
  obtain ⟨hd,hr,he⟩ := h
  have hu : Tendsto (fun i => (x i + y i)/2 + d i) atTop (𝓝 2) := by
    convert ((hx.add hy).div_const 2).add hd using 1
    norm_num
  have hn : ∀ᶠ i in atTop, (x i + y i)/2 + d i ≠ 0 :=
    hu.eventually_ne (by norm_num)
  have hq := (he.sub ((hr.pow 2).div_const 12)).div hu (by norm_num)
  rw [show (K/12 - (0:ℝ)^2/12)/2 = K/24 by ring] at hq
  apply hq.congr'
  filter_upwards [hn] with i hi
  apply (div_eq_iff hi).mpr
  dsimp only
  rw [div_pow]
  ring

def ratio (x y z a b c : Read) (i : ℕ) :=
  (a i + b i + c i)/(x i + y i + z i)

/-- The normalized triangle deficit converges to the sectional curvature.
All radial perturbations allowed by the side hypotheses cancel. -/
theorem triangle {x y z a b c t : Read} {K : ℝ}
    (hx : Tendsto x atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 1))
    (hz : Tendsto z atTop (𝓝 1)) (ha : side x y a t K)
    (hb : side y z b t K) (hc : side z x c t K) :
    Tendsto (fun i => 24 * (1 - ratio x y z a b c i)/t i^2) atTop (𝓝 K) := by
  have h := ((chord hx hy ha).add (chord hy hz hb)).add (chord hz hx hc)
  have hr : Tendsto (fun i => x i + y i + z i) atTop (𝓝 3) := by
    convert (hx.add hy).add hz using 1
    norm_num
  have hn : ∀ᶠ i in atTop, x i + y i + z i ≠ 0 :=
    hr.eventually_ne (by norm_num)
  have hg := (h.const_mul 24).div hr (by norm_num)
  rw [show 24 * (K/24 + K/24 + K/24)/3 = K by ring] at hg
  apply hg.congr'
  filter_upwards [hn] with i hi
  apply (div_eq_iff hi).mpr
  unfold ratio
  rw [div_mul_eq_mul_div, mul_assoc, sub_mul, div_mul_cancel₀ _ hi]
  ring

theorem gain (a b c x y z m : ℝ) (hm : m ≠ 0) :
    (m*a + m*b + m*c)/(m*x + m*y + m*z) = (a+b+c)/(x+y+z) := by
  rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, mul_div_mul_left _ _ hm]

/-- Signature (-+++). e_i are the time-space section numerators.
s_i are the three spatial sections, in complementary index order. -/
theorem einstein (e₁ e₂ e₃ s₁ s₂ s₃ : ℝ) :
    let ric00 := e₁+e₂+e₃
    let scalar := -ric00 + (-e₁+s₂+s₃) + (-e₂+s₁+s₃) + (-e₃+s₁+s₂)
    ric00 + scalar/2 = s₁+s₂+s₃ := by
  dsimp only
  ring

end ATGGR.Limit
