import Wilansky.TopologyForAnalysis.Chapter08.SphereExamples
import Wilansky.TopologyForAnalysis.Chapter06.RealTests
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Instances.CantorSet

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Filter Topology TopologicalSpace
universe u
variable {X : Type u} [TopologicalSpace X]

abbrev p164_l36 (A : Type*) := A → unitInterval
abbrev Cube := p164_l36
def p164_l28 (x : X) : Cube C(X,unitInterval) := fun f => f x
abbrev Evaluate := @p164_l28
abbrev p164_l30 (X : Type*) [TopologicalSpace X] := range (Evaluate (X := X))
abbrev EvaluationImage := p164_l30

theorem evaluationContinuous : Continuous (Evaluate (X := X)) :=
  continuous_pi fun f => f.continuous

theorem theorem_8_2_1 [T35Space X] : IsEmbedding (Evaluate (X := X)) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (evaluationContinuous.tendsto x)) ?_,?_⟩
  · intro N near
    obtain ⟨U,inside,opened,hit⟩ := mem_nhds_iff.mp near
    obtain ⟨f,regular,zero,one⟩ := completelyRegularSpace_iff_isOpen.mp
      (inferInstance : CompletelyRegularSpace X) x U opened hit
    let test : C(X,unitInterval) := ⟨f,regular⟩
    have good : Evaluate x ∈ (fun p : Cube C(X,unitInterval) => p test) ⁻¹' {1}ᶜ :=
      show f x ≠ 1 by rw [zero]; exact zero_ne_one
    refine ⟨_,((isOpen_compl_singleton.preimage (continuous_apply test)).mem_nhds good),?_⟩
    intro y passes
    exact inside (Classical.byContradiction fun outside => passes (one outside))
  · intro x y equal
    by_contra distinct
    obtain ⟨f,regular,separates⟩ := separatesPoints_continuous_of_t35Space_Icc distinct
    exact separates (congrFun equal ⟨f,regular⟩)
abbrev TychonoffEvaluationEmbedding := @theorem_8_2_1

theorem p164_l25 [T35Space X] :
    (inferInstance : TopologicalSpace X) = induced Evaluate inferInstance :=
  theorem_8_2_1.eq_induced
abbrev WeakTopologyOfIntervalTests := @p164_l25

theorem theorem_8_2_2 :
    T35Space X ↔ ∃ A : Type u, ∃ e : X → Cube A, IsEmbedding e :=
  ⟨fun _ => ⟨C(X,unitInterval),Evaluate,theorem_8_2_1⟩,
    fun ⟨_,_,embedding⟩ => embedding.t35Space⟩
abbrev CubeSubspacesExactlyTychonoff := @theorem_8_2_2

variable {A : Type*} (tests : A → C(X,unitInterval))
def problem_8_2_1_def (x : X) (a : A) := tests a x
abbrev TestEvaluation := @problem_8_2_1_def
theorem problem_8_2_1 [Nonempty A] : Continuous (TestEvaluation tests) :=
  continuous_pi fun i => (tests i).continuous
abbrev TestEvaluationContinuous := @problem_8_2_1
theorem problem_8_2_2 [Nonempty A] :
    Function.Injective (TestEvaluation tests) ↔ ∀ x y : X, x ≠ y → ∃ a, tests a x ≠ tests a y := by
  constructor
  · intro injective x y different
    by_contra! agree
    exact different (injective (funext agree))
  · intro separates x y agree
    by_contra different
    obtain ⟨i,distinct⟩ := separates x y different
    exact distinct (congrFun agree i)
abbrev InjectiveExactlyWhenTestsSeparate := @problem_8_2_2

def problem_8_2_3_def := (∀ x y : X, x ≠ y → ∃ a, tests a x ≠ tests a y) ∧
  ∀ F : Filter X, F.NeBot → ∀ x : X, (∀ a, Tendsto (tests a) F (𝓝 (tests a x))) → F ≤ 𝓝 x
abbrev Determining := @problem_8_2_3_def

theorem problem_8_2_3 [Nonempty A] : IsEmbedding (TestEvaluation tests) ↔ Determining tests := by
  constructor
  · intro embedding
    refine ⟨(problem_8_2_2 tests).mp embedding.injective,fun F _ x limits => ?_⟩
    rw [embedding.nhds_eq_comap]
    exact map_le_iff_le_comap.mp (tendsto_pi_nhds.mpr limits)
  · rintro ⟨separates,detects⟩
    refine ⟨isInducing_iff_nhds.mpr fun x => ?_,(problem_8_2_2 tests).mpr separates⟩
    have forward := map_le_iff_le_comap.mp ((problem_8_2_1 tests).tendsto x)
    exact le_antisymm forward (detects _ (neBot_of_le forward) x
      (tendsto_pi_nhds.mp (show Tendsto (TestEvaluation tests)
        (comap (TestEvaluation tests) (𝓝 (TestEvaluation tests x))) _ from tendsto_comap)))
abbrev EmbeddingExactlyWhenDetermining := @problem_8_2_3

theorem problem_8_2_4 [Nonempty A] [T0Space X]
    (detects : ∀ F : Filter X, F.NeBot → ∀ x : X,
      (∀ a, Tendsto (tests a) F (𝓝 (tests a x))) → F ≤ 𝓝 x) : Determining tests := by
  refine ⟨(problem_8_2_2 tests).mp ?_,detects⟩
  intro x y agree
  apply nhds_injective
  apply le_antisymm
  · exact detects _ inferInstance y fun i => by
      rw [← show tests i x = tests i y from congrFun agree i]
      exact (tests i).continuous.tendsto x
  · exact detects _ inferInstance x fun i => by
      rw [show tests i x = tests i y from congrFun agree i]
      exact (tests i).continuous.tendsto y
abbrev TZeroDeterminationForcesSeparation := @problem_8_2_4

theorem problem_8_2_5_a : ∃ f : C(ℝ,unitInterval), Function.Injective f := by
  let coordinate := openSegmentLine.symm
  refine ⟨⟨fun x => ⟨(coordinate x).val,(coordinate x).property.1.le,
    (coordinate x).property.2.le⟩, (continuous_subtype_val.comp coordinate.continuous).subtype_mk _⟩,
    ?_⟩
  intro x y equal
  apply coordinate.injective
  exact Subtype.ext (congrArg (fun value : unitInterval => value.val) equal)
abbrev SingleSeparatingIntervalCoordinate := problem_8_2_5_a

theorem problem_8_2_5_b (f : C(ℝ,unitInterval)) (separates : Function.Injective f) :
    Determining (fun _ : Unit => f) := by
  have embedding : IsEmbedding f := by
    rcases f.continuous.strictMono_of_inj separates with increasing | decreasing
    · exact increasing.isEmbedding_of_ordConnected (isPreconnected_range f.continuous).ordConnected
    · have increasing : StrictMono (fun t : ℝ => OrderDual.toDual (f t)) := decreasing
      have regular : Continuous (fun t : ℝ => OrderDual.toDual (f t)) := f.continuous
      exact increasing.isEmbedding_of_ordConnected (isPreconnected_range regular).ordConnected
  refine ⟨fun x y different => ⟨(),separates.ne different⟩,fun F _ x limits => ?_⟩
  rw [embedding.nhds_eq_comap]
  exact map_le_iff_le_comap.mp (limits ())
abbrev SingleSeparatingRealTestDetermines := problem_8_2_5_b

def problem_8_2_101_def (k : ℕ+) (x : ℝ) := x / (k.val + x^2 : ℝ)
abbrev RationalCoordinate := problem_8_2_101_def

theorem problem_8_2_101_counterexample : RationalCoordinate 1 (-1) ∉ unitInterval := by
  norm_num [RationalCoordinate,problem_8_2_101_def,unitInterval]
abbrev NegativeCoordinateOutsideUnitSquare := problem_8_2_101_counterexample

theorem problem_8_2_101_injective :
    Function.Injective fun x => (RationalCoordinate 1 x,RationalCoordinate 2 x) := by
  intro x y equal
  have left := congrArg Prod.fst equal
  have right := congrArg Prod.snd equal
  norm_num [RationalCoordinate,problem_8_2_101_def] at left right
  have posOne (t : ℝ) : 0 < 1+t^2 := by positivity
  have posTwo (t : ℝ) : 0 < 2+t^2 := by positivity
  rw [div_eq_div_iff (posOne x).ne' (posOne y).ne'] at left
  rw [div_eq_div_iff (posTwo x).ne' (posTwo y).ne'] at right
  linarith
abbrev RationalCoordinatePairSeparates := problem_8_2_101_injective

theorem problem_8_2_102 :
    (∀ k : ℕ+, Tendsto (RationalCoordinate k) atTop (𝓝 (RationalCoordinate k 0))) ∧
    ¬ (atTop : Filter ℝ) ≤ 𝓝 0 := by
  constructor
  · intro k
    have zero : RationalCoordinate k 0 = 0 := by simp [RationalCoordinate,problem_8_2_101_def]
    rw [zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x positive
      unfold RationalCoordinate problem_8_2_101_def; positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x positive
      unfold RationalCoordinate problem_8_2_101_def
      rw [← one_div,div_le_div_iff₀ (by positivity) positive]
      nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
  · intro le
    have small : ∀ᶠ x : ℝ in atTop, x < 1 := le (gt_mem_nhds zero_lt_one)
    obtain ⟨x,small,large⟩ := (small.and (eventually_gt_atTop (1:ℝ))).exists
    exact small.not_ge large.le
abbrev RationalTestsMissDivergence := problem_8_2_102

theorem problem_8_2_101_inverse :
    ¬ IsEmbedding (fun t => (RationalCoordinate 1 t,RationalCoordinate 2 t)) := by
  intro embedding
  apply problem_8_2_102.2
  have limit : Tendsto (id : ℝ → ℝ) atTop (𝓝 0) :=
    embedding.tendsto_nhds_iff.mpr ((problem_8_2_102.1 1).prodMk_nhds (problem_8_2_102.1 2))
  exact tendsto_id'.mp limit
abbrev RationalCoordinatePairFailsToEmbed := problem_8_2_101_inverse

-- One half added to each coordinate because of Errata Wilansky-041.
theorem problem_8_2_101_corrected :
    ∃ f g : C(ℝ,unitInterval), (∀ x, (f x : ℝ) = RationalCoordinate 1 x + 1/2) ∧
      (∀ x, (g x : ℝ) = RationalCoordinate 2 x + 1/2) ∧
      Function.Injective (fun x => (f x,g x)) ∧ ¬ IsEmbedding (fun x => (f x,g x)) := by
  have denominatorPositive (k : ℕ+) (x : ℝ) : 0 < (k.val : ℝ) + x^2 :=
    add_pos_of_pos_of_nonneg (by exact_mod_cast k.property) (sq_nonneg x)
  have bounds (k : ℕ+) (x : ℝ) : RationalCoordinate k x + 1/2 ∈ unitInterval := by
    have one : (1 : ℝ) ≤ k.val := by exact_mod_cast k.property
    have positive := denominatorPositive k x
    unfold RationalCoordinate problem_8_2_101_def
    constructor
    · rw [← sub_le_iff_le_add,le_div_iff₀ positive]
      nlinarith [sq_nonneg (x+1)]
    · rw [← le_sub_iff_add_le,div_le_iff₀ positive]
      nlinarith [sq_nonneg (x-1)]
  let shifted (k : ℕ+) : C(ℝ,unitInterval) :=
    ⟨fun x => ⟨_,bounds k x⟩,Continuous.subtype_mk (by
      unfold RationalCoordinate problem_8_2_101_def
      exact (continuous_id.div ((continuous_const (y := (k.val : ℝ))).add (continuous_id.pow 2))
        (fun x : ℝ => (denominatorPositive k x).ne')).add continuous_const) _⟩
  refine ⟨shifted 1,shifted 2,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro x y equal
    apply problem_8_2_101_injective
    exact Prod.ext (add_right_cancel (congrArg (fun p : unitInterval × unitInterval => p.1.val) equal))
      (add_right_cancel (congrArg (fun p : unitInterval × unitInterval => p.2.val) equal))
  · intro embedding
    have limit (k : ℕ+) : Tendsto (shifted k) atTop (𝓝 (shifted k 0)) :=
      tendsto_subtype_rng.mpr ((problem_8_2_102.1 k).add tendsto_const_nhds)
    apply problem_8_2_102.2
    exact tendsto_id'.mp (embedding.tendsto_nhds_iff.mpr
      ((limit 1).prodMk_nhds (limit 2)))
abbrev ShiftedRationalCoordinatesGiveNonembeddingInSquare := problem_8_2_101_corrected

theorem problem_8_2_106 : ¬ Function.Surjective (Evaluate (X := X)) := by
  intro onto
  obtain ⟨x,equal⟩ := onto (fun _ => 1)
  exact (zero_ne_one : (0 : unitInterval) ≠ 1) (congrFun equal (ContinuousMap.const X 0))
abbrev EvaluationOmitsConstantOneVector := @problem_8_2_106

theorem problem_8_2_201 : ∃ f g : C(ℝ,unitInterval), f ≠ g ∧
    Function.Surjective (fun x => (f x,g x)) := by
  obtain ⟨curve,cont,onto⟩ :=
    exists_nat_bool_continuous_surjective_of_compact (unitInterval × unitInterval)
  let cantorCurve := curve ∘ cantorSetHomeomorphNatToBool
  have regular : Continuous cantorCurve := cont.comp cantorSetHomeomorphNatToBool.continuous
  let realPair : C(cantorSet,ℝ × ℝ) := ⟨fun x => ((cantorCurve x).1,(cantorCurve x).2),
    (continuous_subtype_val.comp regular.fst).prodMk (continuous_subtype_val.comp regular.snd)⟩
  obtain ⟨extend,equal⟩ := realPair.exists_extension' isClosed_cantorSet.isClosedEmbedding_subtypeVal
  let f : C(ℝ,unitInterval) := ⟨fun x => projIcc _ _ zero_le_one (extend x).1,
    continuous_projIcc.comp extend.continuous.fst⟩
  let g : C(ℝ,unitInterval) := ⟨fun x => projIcc _ _ zero_le_one (extend x).2,
    continuous_projIcc.comp extend.continuous.snd⟩
  have fills : Function.Surjective (fun x => (f x,g x)) := by
    intro point
    obtain ⟨x,rfl⟩ := (onto.comp cantorSetHomeomorphNatToBool.surjective) point
    have same : extend x.val = realPair x := congrFun equal x
    exact ⟨x.val,by simp [f,g,same,realPair,cantorCurve,Function.comp_def]⟩
  refine ⟨f,g,fun same => ?_,fills⟩
  obtain ⟨x,both⟩ := fills (0,1)
  exact (zero_ne_one : (0 : unitInterval) ≠ 1)
    ((congrArg Prod.fst both).symm.trans ((DFunLike.congr_fun same x).trans (congrArg Prod.snd both)))
abbrev TwoRealTestsFillSquare := problem_8_2_201

end Wilansky.TopologyForAnalysis.Chapter08
