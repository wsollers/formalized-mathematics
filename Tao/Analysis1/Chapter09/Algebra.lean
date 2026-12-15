import Tao.Analysis1.Chapter09.Compactness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Irrational

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter
open scoped Topology

-- 234:43-235:6 The three formulas have a unique real value at every input; the divisor is positive.
theorem p234_l43 (x : ℝ) :
    0 < x^2 + 1 ∧ (∃! y : ℝ, y = x^2 + 3*x + 5) ∧
    (∃! y : ℝ, y = (2:ℝ)^x / (x^2+1)) ∧ ∃! y : ℝ, y = Real.sin x * Real.exp x :=
  ⟨by positivity,⟨_,rfl,fun _ h => h⟩,⟨_,rfl,fun _ h => h⟩,⟨_,rfl,fun _ h => h⟩⟩
abbrev TotalFormulaExamples := p234_l43

-- 235:6-12 The indicator of the rational subset.
def p235_l08 (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Qset then 1 else 0
abbrev RationalIndicator := p235_l08

-- 235:13-16 The grammar admits only everywhere-defined quotients and real square roots.
inductive p235_l13 : (ℝ → ℝ) → Prop
  | input : p235_l13 id
  | constant (c : ℝ) : p235_l13 (fun _ => c)
  | add {f g} : p235_l13 f → p235_l13 g → p235_l13 (f + g)
  | sub {f g} : p235_l13 f → p235_l13 g → p235_l13 (f - g)
  | mul {f g} : p235_l13 f → p235_l13 g → p235_l13 (f * g)
  | div {f g} : p235_l13 f → p235_l13 g → (∀ x, g x ≠ 0) → p235_l13 (f / g)
  | sqrt {f} : p235_l13 f → (∀ x, 0 ≤ f x) → p235_l13 (fun x => Real.sqrt (f x))
abbrev RadicalFormula := p235_l13

theorem formulaContinuous {f : ℝ → ℝ} (h : RadicalFormula f) : Continuous f := by
  induction h with
  | input => exact continuous_id
  | constant => exact continuous_const
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ p a b => exact a.div b p
  | sqrt _ _ a => exact a.sqrt

-- 235:13-16 The rational indicator cannot be built from such formulas.
theorem p235_l13_failure : ¬RadicalFormula RationalIndicator := by
  intro h
  have p : IsClosed (RationalIndicator ⁻¹' {1}) := isClosed_singleton.preimage (formulaContinuous h)
  have e : RationalIndicator ⁻¹' {1} = Qset := by
    classical
    ext x
    by_cases m : x ∈ Qset <;> simp [RationalIndicator,p235_l08,m]
  exact ClosedNumberExamples.2.2.2 (e ▸ p)
abbrev IndicatorNotRadical := p235_l13_failure

-- 235:17-21 Restricting the argument keeps precisely the given domain.
def p235_l17 (X : Set ℝ) (f : ℝ → ℝ) : X → ℝ := fun x => f x
abbrev OnDomain := p235_l17

-- 235:22-25 Restricted squaring still squares, but zero cannot be supplied.
theorem p235_l22 :
    (∀ x : Icc (1:ℝ) 2, OnDomain _ (fun y => y^2) x = (x:ℝ)^2) ∧
      ¬∃ x : Icc (1:ℝ) 2, (x:ℝ) = 0 := by
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨x,h⟩
  linarith [x.property.1]
abbrev RestrictedSquaring := p235_l22

-- 235:26-32 Restrict the codomain only with a range proof.
def p235_l26 (Y : Set ℝ) (f : ℝ → ℝ) (m : ∀ x, f x ∈ Y) : ℝ → Y :=
  fun x => ⟨f x,m x⟩
abbrev IntoCodomain := p235_l26

-- 235:28-32 Squaring lands in the nonnegative ray, a proper subset of the original codomain.
theorem p235_l28 (x : ℝ) :
    ((IntoCodomain (Ici 0) (fun y => y^2) sq_nonneg x : Ici (0:ℝ)) : ℝ) = x^2 ∧
    Ici (0:ℝ) ≠ univ :=
  ⟨rfl,fun h => by have : (-1:ℝ) ∈ Ici 0 := h.symm ▸ mem_univ _; norm_num at this⟩
abbrev NonnegativeSquareTarget := p235_l28

-- 236:8-10 Graphs are subsets of the real plane with the prescribed first coordinate.
def p236_l08 (X : Set ℝ) (f : ℝ → ℝ) := {p : ℝ × ℝ | p.1 ∈ X ∧ p.2 = f p.1}
abbrev RealGraph := p236_l08

-- 236:8-10 The plane graph lies in the domain strip and projects onto the domain.
theorem p236_l09 (X : Set ℝ) (f : ℝ → ℝ) :
    RealGraph X f ⊆ X ×ˢ univ ∧ Prod.fst '' RealGraph X f = X :=
  ⟨fun _ h => ⟨h.1,mem_univ _⟩,Subset.antisymm (by rintro _ ⟨p,h,rfl⟩; exact h.1)
    (fun x h => ⟨(x,f x),⟨h,rfl⟩,rfl⟩)⟩
abbrev GraphStrip := p236_l09

-- 235:33-41 Agreement on a smaller domain does not give equal graphs.
theorem p235_l37 : RealGraph univ (fun x => x^2) ≠ RealGraph (Icc 1 2) (fun x => x^2) := by
  intro h
  have p : (0,0) ∈ RealGraph univ (fun x => x^2) := ⟨mem_univ _,by norm_num⟩
  rw [h] at p
  norm_num [RealGraph,p236_l08] at p
abbrev DistinctSquareGraphs := p235_l37

-- 235:42-236:7 Equal values at three do not imply equal derivatives there.
theorem p236_l04 : (3:ℝ)^2 = 9 ∧ HasDerivAt (fun x : ℝ => x^2) 6 3 ∧
    HasDerivAt (fun _ : ℝ => (9:ℝ)) 0 3 ∧ (6:ℝ) ≠ 0 := by
  refine ⟨by norm_num,?_,hasDerivAt_const _ _,by norm_num⟩
  have h := hasDerivAt_pow 2 (3:ℝ)
  norm_num at h
  exact h
abbrev DerivativeNeedsFunction := p236_l04

variable {X : Type*} (f g : X → ℝ) (x : X)

-- 236:25-28 Add at the common input.
theorem definition_9_2_1_add : (f+g) x = f x + g x := rfl
abbrev EvaluateSum := @definition_9_2_1_add

-- 236:29-30 Subtract at the common input.
theorem definition_9_2_1_sub : (f-g) x = f x - g x := rfl
abbrev EvaluateDifference := @definition_9_2_1_sub

-- 236:31-32 Function join takes pointwise maxima.
theorem definition_9_2_1_max : (f ⊔ g) x = max (f x) (g x) := rfl
abbrev EvaluateMaximum := @definition_9_2_1_max

-- 236:33-34 Function meet takes pointwise minima.
theorem definition_9_2_1_min : (f ⊓ g) x = min (f x) (g x) := rfl
abbrev EvaluateMinimum := @definition_9_2_1_min

-- 236:35-36 Multiply at the common input.
theorem definition_9_2_1_mul : (f*g) x = f x * g x := rfl
abbrev EvaluateProduct := @definition_9_2_1_mul

-- 237:4-6 Divide only when the denominator never vanishes.
theorem definition_9_2_1_div (h : ∀ y, g y ≠ 0) :
    (f/g) x = f x / g x ∧ (f/g) x * g x = f x := ⟨rfl,div_mul_cancel₀ _ (h x)⟩
abbrev EvaluateQuotient := @definition_9_2_1_div

-- 237:7-9 Real scalars multiply each value.
theorem definition_9_2_1_scalar (c : ℝ) : (c • f) x = c * f x := rfl
abbrev EvaluateScaling := @definition_9_2_1_scalar

-- 237:10-17 Multiplication of squaring by doubling gives neither composite.
theorem example_9_2_2 :
    let u : ℝ → ℝ := fun t => t^2
    let v : ℝ → ℝ := fun t => 2*t
    (∀ t, (u+v) t = t^2 + 2*t ∧ (u*v) t = 2*t^3 ∧ (u-v) t = t^2 - 2*t ∧
      ((6:ℝ) • u) t = 6*t^2 ∧ (u ∘ v) t = 4*t^2 ∧ (v ∘ u) t = 2*t^2) ∧
    u*v ≠ u ∘ v ∧ u*v ≠ v ∘ u := by
  intro u v
  refine ⟨fun t => ⟨rfl,?_,rfl,rfl,?_,rfl⟩,fun h => ?_,fun h => ?_⟩
  · change t^2 * (2*t) = _
    ring
  · change (2*t)^2 = _
    ring
  · have k := congrFun h 3
    norm_num [u,v] at k
  · have k := congrFun h 3
    norm_num [u,v] at k
abbrev SquareAndDouble := example_9_2_2

-- 237:19-22 Precomposition preserves addition.
theorem exercise_9_2_1_a (u v w : ℝ → ℝ) : (u+v) ∘ w = u ∘ w + v ∘ w := rfl
abbrev PrecompositionAdditive := exercise_9_2_1_a

-- 237:19-23 Postcomposition with the constant one is not additive.
theorem exercise_9_2_1_b : ∃ u v w : ℝ → ℝ, u ∘ (v+w) ≠ u ∘ v + u ∘ w := by
  refine ⟨fun _ => 1,id,id,fun h => ?_⟩
  have k := congrFun h 0
  norm_num at k
abbrev PostcompositionNotAdditive := exercise_9_2_1_b

-- 237:19-24 Right multiplication distributes.
theorem exercise_9_2_1_c (u v w : ℝ → ℝ) : (u+v)*w = u*w + v*w := add_mul _ _ _
abbrev RightFunctionDistribution := exercise_9_2_1_c

-- 237:19-25 Left multiplication distributes.
theorem exercise_9_2_1_d (u v w : ℝ → ℝ) : u*(v+w) = u*v + u*w := mul_add _ _ _
abbrev LeftFunctionDistribution := exercise_9_2_1_d

end Tao.Analysis1.Chapter09
