import Wilansky.TopologyForAnalysis.Chapter01.Conventions
import Wilansky.TopologyForAnalysis.Chapter04.Continuity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X] {f g : X → ℝ}

theorem theorem_4_2_6_a (first : Continuous f) (second : Continuous g) (t : ℝ) :
    Continuous fun x => t * f x + g x := (continuous_const.mul first).add second
abbrev ContinuousLinearCombination := @theorem_4_2_6_a
theorem theorem_4_2_6_b (first : Continuous f) (second : Continuous g) :
    Continuous fun x => f x * g x := first.mul second
abbrev ContinuousProduct := @theorem_4_2_6_b
theorem theorem_4_2_6_c (first : Continuous f) (second : Continuous g) (x : X)
    (nonzero : g x ≠ 0) : ContinuousAt (fun z => f z / g z) x :=
  first.continuousAt.div second.continuousAt nonzero
abbrev ContinuousQuotientAtNonzero := @theorem_4_2_6_c
abbrev p074_l23 (X : Type*) [TopologicalSpace X] := C(X, ℝ)
abbrev RealContinuousMaps := @p074_l23
def example_4_2_2 (X : Type*) [TopologicalSpace X] : CommRing C(X, ℝ) := inferInstance
abbrev RealContinuousFunctionRing := @example_4_2_2
theorem theorem_4_2_8 (continuous : Continuous f) : Continuous (fun x => |f x|) := continuous.abs
abbrev ContinuousModulus := @theorem_4_2_8
theorem theorem_4_2_9_a (first : Continuous f) (second : Continuous g) :
    Continuous fun x => max (f x) (g x) := first.max second
abbrev ContinuousMaximum := @theorem_4_2_9_a
theorem theorem_4_2_9_b (first : Continuous f) (second : Continuous g) :
    Continuous fun x => min (f x) (g x) := first.min second
abbrev ContinuousMinimum := @theorem_4_2_9_b
theorem p074_l44 (a b : ℝ) :
    max a b = (a+b+|a-b|)/2 ∧ min a b = (a+b-|a-b|)/2 := by
  rcases le_total a b with order | order
  · rw [max_eq_right order,min_eq_left order,abs_of_nonpos (sub_nonpos.2 order)]
    constructor <;> ring
  · rw [max_eq_left order,min_eq_right order,abs_of_nonneg (sub_nonneg.2 order)]
    constructor <;> ring
abbrev LatticeOperationsByModulus := p074_l44

section
variable {D S M : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D] [PseudoMetricSpace M]
abbrev p074_l50 (family : D → S → M) (limit : S → M) := TendstoUniformly family limit atTop
abbrev UniformNetLimit := @p074_l50
theorem p075_l07 (family : D → S → M) (limit : S → M) :
    UniformNetLimit family limit ↔
      Tendsto (fun i => ⨆ x, edist (family i x) (limit x)) atTop (𝓝 0) := by
  rw [UniformNetLimit,p074_l50,EMetric.tendstoUniformly_iff,ENNReal.tendsto_nhds_zero]
  constructor
  · intro uniform ε positive
    filter_upwards [uniform ε positive] with i small
    exact iSup_le fun x => by rw [edist_comm]; exact (small x).le
  · intro bound ε positive
    obtain ⟨δ,smaller,strict⟩ := exists_between positive
    filter_upwards [bound δ smaller] with i estimate x
    rw [edist_comm]
    exact (le_iSup (fun y => edist (family i y) (limit y)) x).trans_lt (estimate.trans_lt strict)
abbrev UniformConvergenceBySupremum := @p075_l07

theorem p075_l10 (family : D → S → M) (limit : S → M) :
    UniformNetLimit family limit ↔ ∀ ε > 0, ∃ start, ∀ i ≥ start, ∀ x, dist (family i x) (limit x) < ε := by
  rw [UniformNetLimit,p074_l50,Metric.tendstoUniformly_iff]
  simp only [eventually_atTop]
  simp_rw [dist_comm (limit _) (family _ _)]
abbrev UniformNetThreshold := @p075_l10
theorem theorem_4_2_10 {family : D → X → M} {limit : X → M}
    (continuous : ∀ i, Continuous (family i)) (uniform : UniformNetLimit family limit) :
    Continuous limit := TendstoUniformly.continuous uniform (Eventually.of_forall continuous).frequently
abbrev UniformLimitContinuous := @theorem_4_2_10
end

def p075_l27 [IndiscreteTopology X] (x : X) : C(X, ℝ) ≃+* ℝ where
  toFun f := f x
  invFun := ContinuousMap.const X
  left_inv f := by ext y; exact example_4_2_1 f.continuous x y
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
abbrev IndiscreteEvaluationEquivalence := @p075_l27
theorem p075_l28_corrected {Y : Type*} [TopologicalSpace Y] [IndiscreteTopology Y]
    [IndiscreteTopology X] [Nonempty X] [Nonempty Y] : Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) :=
  ⟨(p075_l27 (Classical.arbitrary X)).trans (p075_l27 (Classical.arbitrary Y)).symm⟩
abbrev NonemptyIndiscreteRingsAgree := @p075_l28_corrected
theorem p075_l28_counterexample : ¬ Nonempty (C(Empty, ℝ) ≃+* C(Unit, ℝ)) := by
  rintro ⟨equivalence⟩
  have same : (0 : C(Empty, ℝ)) = 1 := by ext x; cases x
  have contradiction := congrArg (fun f => equivalence f ()) same
  simpa using contradiction
abbrev EmptySourceRingDegenerates := p075_l28_counterexample

theorem p075_l29 :
    letI : TopologicalSpace Unit := ⊤
    letI : TopologicalSpace Bool := ⊤
    ¬ Nonempty (Unit ≃ Bool) ∧ Nonempty (C(Unit,ℝ) ≃+* C(Bool,ℝ)) := by
  letI : TopologicalSpace Unit := ⊤
  letI : TopologicalSpace Bool := ⊤
  haveI : IndiscreteTopology Unit := ⟨rfl⟩
  haveI : IndiscreteTopology Bool := ⟨rfl⟩
  refine ⟨?_,p075_l28_corrected⟩
  rintro ⟨e⟩
  exact Bool.false_ne_true (e.symm.injective (Subsingleton.elim _ _))
abbrev IndiscreteRingDoesNotRecoverCardinality := p075_l29

theorem theorem_4_2_11 [NormalSpace X] {A B : Set X} (left : IsClosed A) (right : IsClosed B)
    (apart : Disjoint A B) : ∃ separator : C(X, ℝ), EqOn separator 0 A ∧
      EqOn separator 1 B ∧ ∀ x, separator x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed left right apart
abbrev UrysohnSeparator := @theorem_4_2_11

def p075_l40 (A U B : Set X) := IsOpen U ∧ A ⊆ U ∧ closure U ⊆ B
abbrev OpenBetween := @p075_l40
theorem p075_l43 [NormalSpace X] {A B : Set X} (near : B ∈ 𝓝ˢ (closure A)) :
    ∃ U, OpenBetween A U B := by
  obtain ⟨V,opened,includes,inside⟩ := mem_nhdsSet_iff_exists.1 near
  obtain ⟨U,openU,covers,smaller⟩ := normal_exists_closure_subset isClosed_closure opened includes
  exact ⟨U,openU,subset_closure.trans covers,smaller.trans inside⟩
abbrev IntermediateOpenNeighborhood := @p075_l43

theorem problem_4_2_5_a (continuous : Continuous f) (a : ℝ) : IsOpen {x | f x < a} :=
  isOpen_lt continuous continuous_const
abbrev OpenStrictSublevel := @problem_4_2_5_a
theorem problem_4_2_5_b (continuous : Continuous f) (a : ℝ) : IsOpen {x | a < f x} :=
  isOpen_lt continuous_const continuous
abbrev OpenStrictSuperlevel := @problem_4_2_5_b
theorem problem_4_2_5_c (continuous : Continuous f) (a : ℝ) : IsClosed {x | f x = a} :=
  isClosed_eq continuous continuous_const
abbrev ClosedLevel := @problem_4_2_5_c
theorem problem_4_2_5_d (continuous : Continuous f) (a : ℝ) : IsClosed {x | f x ≤ a} :=
  isClosed_le continuous continuous_const
abbrev ClosedSublevel := @problem_4_2_5_d
theorem problem_4_2_5_e (continuous : Continuous f) (a : ℝ) : IsClosed {x | a ≤ f x} :=
  isClosed_le continuous_const continuous
abbrev ClosedSuperlevel := @problem_4_2_5_e

abbrev p077_l50 (S : Set X) : X → ℝ := Chapter01.CharacteristicFunction S
abbrev RealIndicator := @p077_l50
theorem problem_4_2_14 {S : Set X} (both : IsClopen S) : Continuous (RealIndicator S) :=
  both.continuous_indicator continuous_const
abbrev ClopenCharacteristicContinuous := @problem_4_2_14
theorem problem_4_2_14_hint {S : Set X} (both : IsClopen S) {F : Filter X} {x : X}
    (limit : F ≤ 𝓝 x) : ∀ᶠ y in F, RealIndicator S y = RealIndicator S x := by
  by_cases member : x ∈ S
  · filter_upwards [limit (both.2.mem_nhds member)] with y inside
    simp [RealIndicator,p077_l50,Chapter01.CharacteristicFunction,Chapter01.p022_l54,member,inside]
  · filter_upwards [limit (both.1.isOpen_compl.mem_nhds member)] with y outside
    simp [RealIndicator,p077_l50,Chapter01.CharacteristicFunction,Chapter01.p022_l54,member,show y ∉ S from outside]
abbrev ClopenCharacteristicEventuallyConstant := @problem_4_2_14_hint

theorem problem_4_2_15 {S : Type*} {family : ℕ → S → ℝ} {bounds : ℕ → ℝ}
    (finiteSum : Summable bounds) (bounded : ∀ n x, |family n x| < bounds n) :
    TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, family n x)
      (fun x => ∑' n, family n x) atTop :=
  tendstoUniformly_tsum_nat finiteSum fun n x => by simpa [Real.norm_eq_abs] using (bounded n x).le
abbrev WeierstrassMajorantTest := @problem_4_2_15

theorem problem_4_2_16 : Continuous (rationals.restrict (RealIndicator rationals)) ∧
    ∀ x ∈ rationals, ¬ ContinuousAt (RealIndicator rationals) x := by
  constructor
  · have equal : rationals.restrict (RealIndicator rationals) = fun _ => (1 : ℝ) := by
      funext x; simp [RealIndicator,p077_l50,Chapter01.CharacteristicFunction,Chapter01.p022_l54,x.property]
    rw [equal]; exact continuous_const
  · intro x member continuous
    have near : Ioi (0 : ℝ) ∈ 𝓝 (RealIndicator rationals x) :=
      isOpen_Ioi.mem_nhds (by simp [RealIndicator,p077_l50,Chapter01.CharacteristicFunction,Chapter01.p022_l54,member])
    obtain ⟨y,large,irrational⟩ := mem_closure_iff_nhds.1 (dense_irrational x) _
      (continuous.preimage_mem_nhds near)
    have outside : y ∉ rationals := irrational
    simp [RealIndicator,p077_l50,Chapter01.CharacteristicFunction,Chapter01.p022_l54,outside] at large
abbrev RationalIndicatorDiscontinuousOnRationals := problem_4_2_16

-- A single distinguished open singleton suffices for both algebraic failures.
theorem problem_4_2_19_a : ∃ t : TopologicalSpace ℝ, Continuous[t,t] (@id ℝ) ∧
    Continuous[t,t] (fun _ : ℝ => (1 : ℝ)) ∧ ¬ Continuous[t,t] (fun x : ℝ => x + 1) := by
  obtain ⟨t,opens⟩ := (Chapter02.p029_l20 _).1 (Chapter02.problem_2_1_2 ({1} : Set ℝ))
  letI := t
  refine ⟨t,continuous_id,continuous_const,fun continuous => ?_⟩
  have singleton : IsOpen ({1} : Set ℝ) := (opens _).1 (.inr (.inl rfl))
  have alternatives := (opens _).2 (continuous.isOpen_preimage _ singleton)
  have equal : (fun x : ℝ => x + 1) ⁻¹' {1} = {0} := by ext x; simp
  rw [equal] at alternatives
  simp at alternatives
abbrev TranslationFailsContinuity := problem_4_2_19_a
theorem problem_4_2_19_b : ∃ t : TopologicalSpace ℝ, Continuous[t,t] (@id ℝ) ∧
    ¬ Continuous[t,t] (fun x : ℝ => (-1) * x) := by
  obtain ⟨t,opens⟩ := (Chapter02.p029_l20 _).1 (Chapter02.problem_2_1_2 ({1} : Set ℝ))
  letI := t
  refine ⟨t,continuous_id,fun continuous => ?_⟩
  have singleton : IsOpen ({1} : Set ℝ) := (opens _).1 (.inr (.inl rfl))
  have alternatives := (opens _).2 (continuous.isOpen_preimage _ singleton)
  have equal : (fun x : ℝ => (-1) * x) ⁻¹' {1} = {-1} := by ext x; simp
  rw [equal] at alternatives
  norm_num at alternatives
abbrev NegationFailsContinuity := problem_4_2_19_b

end Wilansky.TopologyForAnalysis.Chapter04
