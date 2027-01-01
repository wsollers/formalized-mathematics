import Vasudeva.MetricSpaces.Chapter02.Density
import Vasudeva.MetricSpaces.Chapter02.Intervals
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter
open scoped Topology
variable {X : Type*} [MetricSpace X] {A B : Set X}

abbrev definition_2_4_1_nowhere (A : Set X) := IsNowhereDense A
abbrev NowhereDense := @definition_2_4_1_nowhere

theorem definition_2_4_1_first (A : Set X) : IsMeagre A ↔
    ∃ S : Set (Set X), (∀ U ∈ S, IsNowhereDense U) ∧ S.Countable ∧ A = ⋃₀ S := by
  rw [isMeagre_iff_countable_union_isNowhereDense]
  constructor
  · rintro ⟨S, thin, countable, covers⟩
    refine ⟨(fun U => U ∩ A) '' S, ?_, countable.image _, ?_⟩
    · rintro _ ⟨U, member, rfl⟩; exact (thin U member).mono inter_subset_left
    · ext x
      constructor
      · intro inside
        obtain ⟨U, member, contains⟩ := covers inside
        exact ⟨_, ⟨U, member, rfl⟩, contains, inside⟩
      · rintro ⟨_, ⟨U, _, rfl⟩, _, inside⟩; exact inside
  · rintro ⟨S, thin, countable, rfl⟩
    exact ⟨S, thin, countable, Subset.rfl⟩
abbrev FirstCategoryUnion := @definition_2_4_1_first

abbrev definition_2_4_1_second (A : Set X) := ¬ IsMeagre A
abbrev SecondCategory := @definition_2_4_1_second

theorem remark_2_4_2_i (A : Set X) : IsNowhereDense A ↔ Dense (closure A)ᶜ :=
  interior_eq_empty_iff_dense_compl
abbrev DenseOutsideClosure := @remark_2_4_2_i
theorem remark_2_4_2_ii (unit : UnitDiscrete X) : IsNowhereDense A ↔ A = ∅ := by
  rw [(example_2_1_22_iv unit A).isNowhereDense_iff, (example_2_1_6_iii unit A).interior_eq]
abbrev DiscreteThinSets := @remark_2_4_2_ii
theorem remark_2_4_2_iii : ¬ IsNowhereDense (Ioo (1 : ℝ) 2) ∧ ¬Dense (Ioo (1 : ℝ) 2) ∧
    (closure (Ioo (1 : ℝ) 2))ᶜ = Iio 1 ∪ Ioi 2 := by
  rw [IsNowhereDense, dense_iff_closure_eq, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), interior_Icc]
  refine ⟨(nonempty_Ioo.mpr (by norm_num : (1 : ℝ) < 2)).ne_empty, ?_, ?_⟩
  · intro equality
    have : (0 : ℝ) ∈ Icc 1 2 := by rw [equality]; trivial
    norm_num at this
  · ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]; grind
abbrev NeitherDenseNorNowhereDense := remark_2_4_2_iii
theorem remark_2_4_2_iv (A : Set X) : IsMeagre A ∨ SecondCategory A := Classical.em _
abbrev CategoryDichotomy := @remark_2_4_2_iv

theorem remark_2_4_2_v : IsMeagre (∅ : Set X) ∧ IsMeagre rationalPoints := by
  refine ⟨IsMeagre.empty, isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨range (fun q : ℚ => ({(q : ℝ)} : Set ℝ)), ?_, countable_range _, ?_⟩⟩
  · rintro _ ⟨q, rfl⟩
    rw [isClosed_singleton.isNowhereDense_iff, ← Icc_self, interior_Icc, Ioo_self]
  · rintro _ ⟨q, rfl⟩; exact ⟨_, ⟨q, rfl⟩, rfl⟩
abbrev EmptyAndRationalMeagre := @remark_2_4_2_v
theorem remark_2_4_2_vi {S : ℕ → Set X} (small : ∀ n, IsMeagre (S n)) :
    IsMeagre (⋃ n, S n) := isMeagre_iUnion small
abbrev MeagreCountableUnion := @remark_2_4_2_vi
theorem remark_2_4_2_vii (cover : A ∪ B = univ) (small : IsMeagre A)
    (large : SecondCategory (univ : Set X)) : SecondCategory B :=
  fun other => large (cover ▸ small.union other)
abbrev SecondCategoryRemainder := @remark_2_4_2_vii
theorem remark_2_4_2_viii (subset : A ⊆ B) : (IsNowhereDense B → IsNowhereDense A) ∧
    (IsMeagre B → IsMeagre A) := ⟨fun thin => thin.mono subset, fun small => small.mono subset⟩
abbrev ThinSubsets := @remark_2_4_2_viii

theorem theorem_2_4_3 (X : Type*) [MetricSpace X] [Nonempty X] [CompleteSpace X] :
    SecondCategory (univ : Set X) := not_isMeagre_of_isOpen isOpen_univ univ_nonempty
abbrev BaireCategoryTheorem := @theorem_2_4_3

theorem p096_l28 (thin : IsNowhereDense A) (x : X) {r : ℝ} (positive : 0 < r) :
    ∃ y δ, 0 < δ ∧ δ < r/2 ∧ closedBall y δ ⊆ ball x r ∩ (closure A)ᶜ := by
  obtain ⟨y, outside, near⟩ := Metric.mem_closure_iff.mp ((remark_2_4_2_i A).mp thin x) r positive
  obtain ⟨ε, good, fits⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.inter isClosed_closure.isOpen_compl) y
      (show y ∈ ball x r ∩ (closure A)ᶜ from ⟨by rw [mem_ball, dist_comm]; exact near, outside⟩)
  exact ⟨y, min (r/4) (ε/2), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith),
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))).trans fits⟩
abbrev NestedAvoidanceStep := @p096_l28

theorem corollary_2_4_4 : SecondCategory {x : ℝ | Irrational x} :=
  remark_2_4_2_vii (union_compl_self rationalPoints) (remark_2_4_2_v (X := ℝ)).2
    (theorem_2_4_3 ℝ)
abbrev IrrationalsSecondCategory := corollary_2_4_4

theorem p097_l23 {U : Set ℝ} (small : IsMeagre U) (shift : ℝ) :
    IsMeagre {x : ℝ | x + shift ∈ U} :=
  IsMeagre.preimage_of_isOpenMap (continuous_id.add continuous_const)
    (isOpenMap_add_right shift) small
abbrev TranslatesPreserveMeagreness := @p097_l23

theorem p097_l24 {U : Set ℝ} (opened : IsOpen U) (inhabited : U.Nonempty) :
    (⋃ q : ℚ, {x : ℝ | x + (q : ℝ) ∈ U}) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, member⟩ := inhabited
  obtain ⟨q, fits⟩ := p075_l38 ((fun r : ℝ => x + r) ⁻¹' U)
    (opened.preimage (continuous_const.add continuous_id))
    ⟨y - x, by
      change x + (y - x) ∈ U
      rwa [show x + (y - x) = y by ring]⟩
  exact mem_iUnion.mpr ⟨q, fits⟩
abbrev RationalTranslatesCoverLine := @p097_l24

theorem corollary_2_4_5 {I : Set ℝ} (opened : IsOpen I) (inhabited : I.Nonempty) :
    SecondCategory I := by
  intro small
  have cover := isMeagre_iUnion fun q : ℚ => p097_l23 small (q : ℝ)
  rw [p097_l24 opened inhabited] at cover
  exact theorem_2_4_3 ℝ cover
abbrev OpenIntervalsSecondCategory := @corollary_2_4_5

theorem theorem_2_4_6 {ι : Type*} (f : ι → ℝ → ℝ) (continuous : ∀ i, Continuous (f i))
    (pointwise : ∀ x, ∃ M > 0, ∀ i, |f i x| ≤ M) :
    ∃ M > 0, ∃ U : Set ℝ, U.Nonempty ∧ IsOpen U ∧ ∀ x ∈ U, ∀ i, |f i x| ≤ M := by
  let F := fun n : ℕ => ⋂ i, {x | |f i x| ≤ (n : ℝ)+1}
  have closed (n : ℕ) : IsClosed (F n) :=
    isClosed_iInter fun i => isClosed_le (continuous i).abs continuous_const
  have cover : ⋃ n, F n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨M, _, bound⟩ := pointwise x
    obtain ⟨n, bigger⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨n, mem_iInter.mpr fun i =>
      show |f i x| ≤ (n : ℝ)+1 by linarith [bound i]⟩
  obtain ⟨x, member⟩ := (dense_iUnion_interior_of_closed closed cover).nonempty
  obtain ⟨n, inside⟩ := mem_iUnion.mp member
  refine ⟨(n : ℝ)+1, by positivity, interior (F n), ⟨x, inside⟩, isOpen_interior, ?_⟩
  intro y belongs i
  have member : y ∈ F n := interior_subset belongs
  have bound := mem_iInter.mp member i
  exact bound
abbrev OsgoodLocalBound := @theorem_2_4_6

abbrev segment := Icc (0 : ℝ) 1
def PrimitiveTower (F : ℕ → ℝ → ℝ) :=
  ContinuousOn (F 0) segment ∧
    ∀ n x, x ∈ segment → HasDerivWithinAt (F (n+1)) (F n x) segment x

private lemma descendZero {F : ℕ → ℝ → ℝ} (tower : PrimitiveTower F)
    {U : Set ℝ} (opened : IsOpen U) (n : ℕ) (zeros : ∀ x ∈ segment ∩ U, F n x = 0) :
    ∀ x ∈ segment ∩ U, F 0 x = 0 := by
  induction n with
  | zero => exact zeros
  | succ n earlier =>
    apply earlier
    rintro x ⟨inside, member⟩
    have same : F (n+1) =ᶠ[𝓝[segment] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (opened.mem_nhds member)]
        with y belongs near using zeros y ⟨belongs, near⟩
    have flat : HasDerivWithinAt (F (n+1)) 0 segment x :=
      (hasDerivWithinAt_const x segment (0 : ℝ)).congr_of_eventuallyEq_of_mem same inside
    exact ((tower.2 n x inside).derivWithin (uniqueDiffOn_Icc_zero_one x inside)).symm.trans
      (flat.derivWithin (uniqueDiffOn_Icc_zero_one x inside))

theorem p098_l07 {F : ℕ → ℝ → ℝ} (tower : PrimitiveTower F) (n : ℕ)
    (zeros : ∀ x ∈ segment, F n x = 0) : ∀ x ∈ segment, F 0 x = 0 :=
  fun x inside => descendZero tower isOpen_univ n (fun t member => zeros t member.1) x ⟨inside, trivial⟩
abbrev ZeroPrimitiveForcesZero := @p098_l07

-- Errata Vasudeva-016: the proof works in neighborhoods relative to `[0, 1]`.
theorem theorem_2_4_7 {F : ℕ → ℝ → ℝ} (tower : PrimitiveTower F)
    (cover : ∀ x ∈ segment, ∃ n : ℕ, F (n+1) x = 0) : ∀ x ∈ segment, F 0 x = 0 := by
  let Z := fun n : ℕ => {x : segment | F (n+1) x = 0}
  have closed (n : ℕ) : IsClosed (Z n) := by
    have continuous : ContinuousOn (F (n+1)) segment :=
      fun x member => (tower.2 n x member).continuousWithinAt
    exact isClosed_eq (continuousOn_iff_continuous_restrict.mp continuous) continuous_const
  have all : ⋃ n, Z n = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (cover x x.property)
  have dense := dense_iUnion_interior_of_closed closed all
  have closedBase : IsClosed {x : segment | F 0 x = 0} :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp tower.1) continuous_const
  have zeros : (⋃ n, interior (Z n)) ⊆ {x : segment | F 0 x = 0} := by
    intro x member
    obtain ⟨n, inside⟩ := mem_iUnion.mp member
    obtain ⟨U, opened, equality⟩ := (theorem_2_2_2_i _).mp (isOpen_interior (s := Z n))
    rw [← equality] at inside
    refine descendZero tower opened (n+1) ?_ x ⟨x.property, inside⟩
    rintro t ⟨belongs, near⟩
    change (⟨t, belongs⟩ : segment) ∈ Z n
    apply interior_subset
    rw [← equality]
    exact near
  exact fun x member => closure_minimal zeros closedBase (dense ⟨x, member⟩)
abbrev PointwiseVanishingPrimitives := @theorem_2_4_7

theorem p098_l37_counterexample : (0 : ℝ) ∈ segment ∧
    ¬∃ ε > 0, Icc (0-ε) (0+ε) ⊆ segment := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  rintro ⟨ε, positive, fits⟩
  have left := (fits (left_mem_Icc.mpr (by linarith))).1
  linarith
abbrev EndpointHasNoSymmetricInterval := p098_l37_counterexample

end Vasudeva.MetricSpaces.Chapter02
