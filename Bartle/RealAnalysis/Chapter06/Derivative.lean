import Bartle.RealAnalysis.Chapter05.Roots
import Bartle.RealAnalysis.Chapter04.Calculations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Filter Set Topology Real Chapter04 Chapter05
open scoped Classical
variable {A B : Set ℝ} {f g : ℝ → ℝ} {c x d e : ℝ}

theorem p170_l39 : HasDerivWithinAt f d A c ↔
    Has A c (fun x => (f x - f c)/(x-c)) d := by
  simp only [hasDerivWithinAt_iff_tendsto_slope, Has, p110_l46, approach,
    show slope f c = fun x => (f x - f c)/(x-c) from funext (slope_def_field f c)]

theorem definition_6_1_1 (_ : c ∈ A) (h : Accum A c) : HasDerivWithinAt f d A c ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, 0 < |x-c| → |x-c| < δ →
      |(f x - f c)/(x-c) - d| < ε :=
  p170_l39.trans (definition_4_1_4 h)

abbrev p170_l37 (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) := DifferentiableWithinAt ℝ f A c

def p170_l52 (f : ℝ → ℝ) (A : Set ℝ) :
    {x // x ∈ A ∧ Accum A x ∧ p170_l37 f A x} → ℝ := fun x => derivWithin f A x

theorem p170_l55 (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
  simpa using hasDerivAt_pow 2 x

theorem theorem_6_1_2 (h : HasDerivWithinAt f d A c) : ContinuousWithinAt f A c :=
  h.continuousWithinAt

theorem p171_l22 : Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨continuous_abs, not_differentiableAt_abs_zero⟩

theorem shiftedCorner (a x : ℝ) : DifferentiableAt ℝ (fun t => |t-a|) x ↔ x ≠ a := by
  constructor
  · intro h he
    subst x
    have hg : DifferentiableAt ℝ (fun t => |t-a|) ((fun z : ℝ => z+a) 0) := by simpa using h
    have H := hg.comp (f := fun z : ℝ => z+a) 0 ((differentiableAt_id (𝕜 := ℝ) (x := (0:ℝ))).add_const a)
    exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using H)
  exact fun h => ((differentiableAt_id (𝕜 := ℝ)).sub_const a).abs (sub_ne_zero.mpr h)

theorem p171_l29 (s : Finset ℝ) : ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ x, DifferentiableAt ℝ f x ↔ x ∉ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuous_const, fun _ => iff_of_true
      (differentiableAt_const _) (by simp)⟩
  | @insert a s ha ih =>
    obtain ⟨f,hf,E⟩ := ih
    refine ⟨fun x => f x + |x-a|, hf.add (by fun_prop), fun x => ?_⟩
    by_cases h : x = a
    · subst x
      simp only [Finset.mem_insert_self,not_true_eq_false,iff_false]
      intro u
      exact (shiftedCorner a a).mp (by simpa [Pi.sub_def] using u.sub ((E a).mpr ha)) rfl
    have D := (shiftedCorner a x).mpr h
    simp only [Finset.mem_insert,h,false_or,← E]
    exact ⟨fun H => by simpa [Pi.sub_def] using H.sub D, fun H => H.add D⟩

abbrev roughTerm (n : ℕ) (x : ℝ) := (1/2:ℝ)^n * cos (3^n*x)
theorem p171_l35 : (∀ x, Summable (fun n => roughTerm n x)) ∧
    Continuous (fun x => ∑' n, roughTerm n x) := by
  have s := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have b (n : ℕ) (x : ℝ) : ‖roughTerm n x‖ ≤ (1/2:ℝ)^n := by
    rw [roughTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  exact ⟨fun x => .of_norm_bounded s (fun n => b n x),
    continuous_tsum (fun n => by unfold roughTerm; fun_prop) s b⟩

theorem theorem_6_1_3_a (k : ℝ) (h : HasDerivWithinAt f d A c) :
    HasDerivWithinAt (fun x => k*f x) (k*d) A c := h.const_mul k

theorem theorem_6_1_3_b (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) :
    HasDerivWithinAt (f+g) (d+e) A c := h.add k

theorem theorem_6_1_3_c (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) :
    HasDerivWithinAt (f*g) (d*g c + f c*e) A c := h.mul k

theorem theorem_6_1_3_d (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c)
    (u : g c ≠ 0) : HasDerivWithinAt (f/g) ((d*g c - f c*e)/g c^2) A c := h.div k u

theorem corollary_6_1_4_a {n : ℕ} {F : Fin n → ℝ → ℝ} {D : Fin n → ℝ}
    (h : ∀ i, HasDerivWithinAt (F i) (D i) A c) :
    HasDerivWithinAt (∑ i, F i) (∑ i, D i) A c := .sum fun i _ => h i

theorem corollary_6_1_4_b {n : ℕ} {F : Fin n → ℝ → ℝ} {D : Fin n → ℝ}
    (h : ∀ i, HasDerivWithinAt (F i) (D i) A c) :
    HasDerivWithinAt (∏ i, F i) (∑ i, (∏ j ∈ Finset.univ.erase i, F j c)*D i) A c :=
  .finsetProd fun i _ => h i

theorem p173_l08 (n : ℕ) (h : HasDerivWithinAt f d A c) :
    HasDerivWithinAt (f^n) (n*f c^(n-1)*d) A c := h.pow n

theorem p173_l13 (m : ℤ) (h : x ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (fun t => t^m) (m*x^(m-1)) x := hasDerivAt_zpow m x h

abbrev p173_l17 (A : Set ℝ) (f : ℝ → ℝ) := derivWithin f A

theorem theorem_6_1_5 : HasDerivWithinAt f d A c ↔ ∃ φ : ℝ → ℝ,
    ContinuousWithinAt φ A c ∧ φ c = d ∧ ∀ x ∈ A, f x - f c = φ x * (x-c) := by
  rw [p170_l39]
  constructor
  · intro h
    let φ := Function.update (fun x => (f x - f c)/(x-c)) c d
    have E : φ c = d := Function.update_self ..
    refine ⟨φ, puncture.mpr ?_, E, fun x _ => ?_⟩
    · rw [E]
      exact h.congr' ((inputs A c).mono fun x hx => (Function.update_of_ne hx.2 _ _).symm)
    · by_cases u : x = c
      · simp [u]
      simp [φ,u,div_mul_cancel₀ _ (sub_ne_zero.mpr u)]
  rintro ⟨φ,h,rfl,F⟩
  exact (puncture.mp h).congr' ((inputs A c).mono fun x hx => by
    dsimp only
    rw [F x hx.1,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx.2)])

theorem p174_l11 (x : ℝ) : HasDerivAt (fun t => t^3) (3*x^2) x :=
  hasDerivWithinAt_univ.mp (theorem_6_1_5.mpr
    ⟨fun t => t^2 + x*t + x^2, by fun_prop, by ring, fun t _ => by ring⟩)

theorem p174_l24 (h : f x ≠ f c) : (g (f x)-g (f c))/(x-c) =
    (g (f x)-g (f c))/(f x-f c)*((f x-f c)/(x-c)) := by
  rw [← mul_div_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem theorem_6_1_6 (u : MapsTo f A B) (h : HasDerivWithinAt f d A c)
    (k : HasDerivWithinAt g e B (f c)) : HasDerivWithinAt (g ∘ f) (e*d) A c :=
  k.comp c h u

theorem p174_l54 {D E : ℝ → ℝ} (u : MapsTo f A B)
    (h : ∀ x ∈ A, HasDerivWithinAt f (D x) A x)
    (k : ∀ y ∈ B, HasDerivWithinAt g (E y) B y) :
    ∀ x ∈ A, HasDerivWithinAt (g ∘ f) (E (f x)*D x) A x :=
  fun _ hx => theorem_6_1_6 u (h _ hx) (k _ (u hx))

abbrev SecantLimit := @p170_l39
abbrev RelativeDerivative := @definition_6_1_1
abbrev RelativeDifferentiability := @p170_l37
abbrev DerivativeDomain := @p170_l52
abbrev SquareDerivative := @p170_l55
abbrev DerivativeContinuity := @theorem_6_1_2
abbrev CornerAtZero := @p171_l22
abbrev FiniteCorners := @p171_l29
abbrev LacunaryCosines := @p171_l35
abbrev ScalarDerivative := @theorem_6_1_3_a
abbrev SumDerivative := @theorem_6_1_3_b
abbrev ProductDerivative := @theorem_6_1_3_c
abbrev QuotientDerivative := @theorem_6_1_3_d
abbrev FiniteSumDerivative := @corollary_6_1_4_a
abbrev FiniteProductDerivative := @corollary_6_1_4_b
abbrev PowerDerivative := @p173_l08
abbrev IntegerDerivative := @p173_l13
abbrev DerivativeOperator := @p173_l17
abbrev CaratheodoryFactor := @theorem_6_1_5
abbrev CubicFactor := @p174_l11
abbrev IntermediateSecant := @p174_l24
abbrev RelativeChainRule := @theorem_6_1_6
abbrev IntervalChainRule := @p174_l54

end
end Bartle.RealAnalysis.Chapter06
