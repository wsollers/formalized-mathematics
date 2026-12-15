import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Example 1.2.11, including the footnote on PDF 26. The scalar extension
by zero is differentiable, but its continuous partial derivatives are not
Fréchet differentiable at the origin. All coordinate derivatives there exist. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter
open scoped Topology

def example_1_2_11_function (x y : ℝ) := x * y ^ 3 / (x ^ 2 + y ^ 2)

abbrev MixedPartialExample := example_1_2_11_function

private def dx (x y : ℝ) := y ^ 3 / (x ^ 2 + y ^ 2) -
  2 * x ^ 2 * y ^ 3 / (x ^ 2 + y ^ 2) ^ 2

private def dy (x y : ℝ) := 3 * x * y ^ 2 / (x ^ 2 + y ^ 2) -
  2 * x * y ^ 4 / (x ^ 2 + y ^ 2) ^ 2

private theorem denom_ne (x y : ℝ) (h : (x, y) ≠ (0, 0)) : x ^ 2 + y ^ 2 ≠ 0 := by
  intro e
  apply h
  apply Prod.ext
  · change x = 0
    by_contra hx
    linarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  · change y = 0
    by_contra hy
    linarith [sq_pos_of_ne_zero hy, sq_nonneg x]

theorem example_1_2_11_y (x y : ℝ) :
    HasDerivAt (example_1_2_11_function x)
      (3 * x * y ^ 2 / (x ^ 2 + y ^ 2) - 2 * x * y ^ 4 / (x ^ 2 + y ^ 2) ^ 2) y := by
  by_cases h : (x, y) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa [show example_1_2_11_function 0 = fun _ => 0 by funext t; simp [example_1_2_11_function], example_1_2_11_function] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hn := denom_ne x y h
  unfold example_1_2_11_function
  apply (((hasDerivAt_pow 3 y).const_mul x).fun_div
    ((hasDerivAt_pow 2 y).const_add (x ^ 2)) hn).congr_deriv
  norm_num <;> field_simp <;> ring

abbrev PartialDerivativeInY := example_1_2_11_y

theorem example_1_2_11_x (x y : ℝ) :
    HasDerivAt (fun t => example_1_2_11_function t y)
      (y ^ 3 / (x ^ 2 + y ^ 2) - 2 * x ^ 2 * y ^ 3 / (x ^ 2 + y ^ 2) ^ 2) x := by
  by_cases h : (x, y) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa [example_1_2_11_function] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hn := denom_ne x y h
  unfold example_1_2_11_function
  apply (((hasDerivAt_id' x).mul_const (y ^ 3)).fun_div
    ((hasDerivAt_pow 2 x).add_const (y ^ 2)) hn).congr_deriv
  norm_num <;> field_simp <;> ring

abbrev PartialDerivativeInX := example_1_2_11_x

private theorem dx_vert (y : ℝ) : dx 0 y = y := by
  by_cases hy : y = 0
  · simp [hy, dx]
  · simp [dx] <;> field_simp <;> ring

private theorem dy_diag (t : ℝ) : dy t t = t := by
  by_cases ht : t = 0
  · simp [ht, dy]
  have h : t ^ 2 + t ^ 2 ≠ 0 := by positivity
  unfold dy
  field_simp <;> ring

private theorem dx_diag (t : ℝ) : dx t t = 0 := by
  by_cases ht : t = 0
  · simp [ht, dx]
  have h : t ^ 2 + t ^ 2 ≠ 0 := by positivity
  unfold dx
  field_simp <;> ring

theorem example_1_2_11_axes :
    (∀ x, deriv (example_1_2_11_function x) 0 = 0) ∧
    (∀ y, deriv (fun x => example_1_2_11_function x y) 0 = y) := by
  constructor
  · intro x
    rw [(example_1_2_11_y x 0).deriv]
    simp
  · intro y
    exact (example_1_2_11_x 0 y).deriv.trans (dx_vert y)

abbrev CoordinateRestrictionsOfFirstPartials := example_1_2_11_axes

theorem example_1_2_11 :
    HasDerivAt (fun x => deriv (example_1_2_11_function x) 0) 0 0 ∧
    HasDerivAt (fun y => deriv (fun x => example_1_2_11_function x y) 0) 1 0 ∧
    (0 : ℝ) ≠ 1 := by
  refine ⟨?_, ?_, zero_ne_one⟩
  · simp_rw [example_1_2_11_axes.1]
    exact hasDerivAt_const _ _
  · simp_rw [example_1_2_11_axes.2]
    exact hasDerivAt_id' 0

abbrev MixedDerivativesDisagree := example_1_2_11

private def q (x y : ℝ) := y ^ 2 / (x ^ 2 + y ^ 2)

private theorem q_bounds (x y : ℝ) : 0 ≤ q x y ∧ q x y ≤ 1 := by
  by_cases h : (x, y) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [q]
  have hp : 0 < x ^ 2 + y ^ 2 :=
    lt_of_le_of_ne (by positivity) (denom_ne x y h).symm
  exact ⟨div_nonneg (sq_nonneg _) hp.le, (div_le_one hp).mpr (le_add_of_nonneg_left (sq_nonneg x))⟩

private theorem quadratic_bound (p : ℝ × ℝ) :
    ‖example_1_2_11_function p.1 p.2‖ ≤ ‖p‖ * ‖p‖ := by
  have e : example_1_2_11_function p.1 p.2 = p.1 * p.2 * q p.1 p.2 := by
    unfold example_1_2_11_function q
    ring
  rw [e, norm_mul, norm_mul, Real.norm_eq_abs (q _ _), abs_of_nonneg (q_bounds _ _).1]
  exact (mul_le_of_le_one_right (by positivity) (q_bounds _ _).2).trans
    (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))

theorem p026_l60_corrected :
    example_1_2_11_function 0 0 = 0 ∧
    Differentiable ℝ (fun p : ℝ × ℝ => example_1_2_11_function p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => example_1_2_11_function p.1 p.2) := by
  have h0 : example_1_2_11_function 0 0 = 0 := by simp [example_1_2_11_function]
  have hd : Differentiable ℝ (fun p : ℝ × ℝ => example_1_2_11_function p.1 p.2) := by
    intro p
    by_cases hp : p = 0
    · subst p
      refine (show HasFDerivAt (fun p : ℝ × ℝ => example_1_2_11_function p.1 p.2)
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 from ?_).differentiableAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with z hz
      have hn : ‖z‖ < c := by simpa [Metric.mem_ball] using hz
      simpa [h0] using (quadratic_bound z).trans
        (mul_le_mul_of_nonneg_right hn.le (norm_nonneg z))
    · have hn : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := denom_ne _ _ hp
      simp only [example_1_2_11_function, div_eq_mul_inv]
      fun_prop (disch := exact hn)
  exact ⟨h0, hd, hd.continuous⟩

abbrev ScalarExtensionIsDifferentiable := p026_l60_corrected

private theorem first_bounds (x y : ℝ) : |dx x y| ≤ |y| ∧ |dy x y| ≤ 3 * |x| := by
  by_cases h : (x, y) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [dx, dy]
  have hn := denom_ne x y h
  have ex : dx x y = y * (q x y * (2 * q x y - 1)) := by
    unfold dx q
    field_simp <;> ring
  have ey : dy x y = x * (q x y * (3 - 2 * q x y)) := by
    unfold dy q
    field_simp <;> ring
  obtain ⟨h₀, h₁⟩ := q_bounds x y
  rw [ex, ey, abs_mul, abs_mul x, mul_comm 3]
  constructor
  · apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_right h₀ (abs_le.mpr ⟨by linarith, by linarith⟩)).trans h₁
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans
      (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem first_regular :
    Continuous (fun p : ℝ × ℝ => dx p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => dy p.1 p.2) ∧
    ∀ p : ℝ × ℝ, p ≠ 0 → DifferentiableAt ℝ (fun z => dx z.1 z.2) p ∧
      DifferentiableAt ℝ (fun z => dy z.1 z.2) p := by
  have away (p : ℝ × ℝ) (hp : p ≠ 0) :
      DifferentiableAt ℝ (fun z => dx z.1 z.2) p ∧ DifferentiableAt ℝ (fun z => dy z.1 z.2) p := by
    have hn : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := denom_ne _ _ hp
    constructor <;> simp only [dx, dy, div_eq_mul_inv] <;>
      fun_prop (disch := first | exact hn | exact pow_ne_zero _ hn)
  refine ⟨continuous_iff_continuousAt.mpr ?_, continuous_iff_continuousAt.mpr ?_, away⟩
  · intro p
    by_cases hp : p = 0
    · subst p
      change Tendsto (fun z : ℝ × ℝ => dx z.1 z.2) (𝓝 0) (𝓝 (dx 0 0))
      rw [dx_vert, tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero (g := fun z : ℝ × ℝ => |z.2|) (fun _ => abs_nonneg _)
        (fun z => (first_bounds z.1 z.2).1)
      simpa using (continuous_snd.tendsto (0 : ℝ × ℝ)).abs
    · exact (away p hp).1.continuousAt
  · intro p
    by_cases hp : p = 0
    · subst p
      change Tendsto (fun z : ℝ × ℝ => dy z.1 z.2) (𝓝 0) (𝓝 (dy 0 0))
      rw [dy_diag, tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero (g := fun z : ℝ × ℝ => 3 * |z.1|) (fun _ => abs_nonneg _)
        (fun z => (first_bounds z.1 z.2).2)
      simpa using (continuous_fst.tendsto (0 : ℝ × ℝ)).abs.const_mul 3
    · exact (away p hp).2.continuousAt

theorem p026_l62_corrected :
    let X := fun p : ℝ × ℝ => deriv (fun x => example_1_2_11_function x p.2) p.1
    let Y := fun p : ℝ × ℝ => deriv (example_1_2_11_function p.1) p.2
    Continuous X ∧ Continuous Y ∧
    (∀ p, p ≠ 0 → DifferentiableAt ℝ X p ∧ DifferentiableAt ℝ Y p) ∧
    HasDerivAt (fun t => X (t, 0)) 0 0 ∧ HasDerivAt (fun t => X (0, t)) 1 0 ∧
    HasDerivAt (fun t => Y (t, 0)) 0 0 ∧ HasDerivAt (fun t => Y (0, t)) 0 0 := by
  dsimp only
  simp_rw [fun x y => (example_1_2_11_x x y).deriv, fun x y => (example_1_2_11_y x y).deriv]
  refine ⟨first_regular.1, first_regular.2.1, first_regular.2.2, ?_, ?_, ?_, ?_⟩
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · change HasDerivAt (fun t => dx 0 t) 1 0
    simp_rw [dx_vert]
    exact hasDerivAt_id' 0
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

abbrev FirstPartialsAreContinuousAndHavePartialDerivatives := p026_l62_corrected

private theorem incompatible_slopes (f : ℝ × ℝ → ℝ) (a b c : ℝ)
    (ha : HasDerivAt (fun t => f (t, 0)) a 0)
    (hb : HasDerivAt (fun t => f (0, t)) b 0)
    (hc : HasDerivAt (fun t => f (t, t)) c 0) (hne : a + b ≠ c) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro h
  have h₁ := hasDerivAt_id' (0 : ℝ)
  have h₀ := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hD : HasFDerivAt f (fderiv ℝ f 0) (0, 0) := h.hasFDerivAt
  have ea := ha.unique (hD.comp_hasDerivAt_of_eq (0 : ℝ) (h₁.prodMk h₀) rfl)
  have eb := hb.unique (hD.comp_hasDerivAt_of_eq (0 : ℝ) (h₀.prodMk h₁) rfl)
  have ec := hc.unique (hD.comp_hasDerivAt_of_eq (0 : ℝ) (h₁.prodMk h₁) rfl)
  apply hne
  rw [ea, eb, ec, ← map_add]
  simp

theorem p026_l62_counterexample :
    ¬ DifferentiableAt ℝ
      (fun p : ℝ × ℝ => deriv (fun x => example_1_2_11_function x p.2) p.1) 0 ∧
    ¬ DifferentiableAt ℝ
      (fun p : ℝ × ℝ => deriv (example_1_2_11_function p.1) p.2) 0 := by
  obtain ⟨_, _, _, hxx, hxy, hyx, hyy⟩ := p026_l62_corrected
  constructor
  · refine incompatible_slopes _ 0 1 0 hxx hxy ?_ (by norm_num)
    have e (t : ℝ) : deriv (fun x => example_1_2_11_function x t) t = 0 :=
      (example_1_2_11_x t t).deriv.trans (dx_diag t)
    simp_rw [e]
    exact hasDerivAt_const _ _
  · refine incompatible_slopes _ 0 0 1 hyx hyy ?_ (by norm_num)
    have e (t : ℝ) : deriv (example_1_2_11_function t) t = t :=
      (example_1_2_11_y t t).deriv.trans (dy_diag t)
    simp_rw [e]
    exact hasDerivAt_id' 0

abbrev FirstPartialsFailTotalDifferentiability := p026_l62_counterexample

end

end Tao.Analysis1.Chapter01
