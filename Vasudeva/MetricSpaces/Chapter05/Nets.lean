import Vasudeva.MetricSpaces.Chapter05.Covers
import Vasudeva.MetricSpaces.Chapter01.Completion
import Mathlib.Algebra.Order.Round

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Bornology Topology Chapter01 Chapter02
open scoped ENNReal
variable {X : Type*} [MetricSpace X] {S T : Set X}

def definition_5_1_7 (ε : ℝ) (A : Set X) :=
  0 < ε ∧ ∀ x : X, ∃ y ∈ A, dist x y < ε
abbrev EpsilonNet := @definition_5_1_7

theorem p180_l43 {ε : ℝ} (positive : 0 < ε) (A : Set X) :
    definition_5_1_7 ε A ↔ univ ⊆ ⋃ y ∈ A, ball y ε := by
  simp [definition_5_1_7, positive, Set.subset_def, mem_ball]
abbrev NetBallCover := @p180_l43

def p180_l47 (ε : ℝ) (A : Set X) := A.Finite ∧ definition_5_1_7 ε A
abbrev FiniteEpsilonNet := @p180_l47

theorem p181_l01 (δ : ℝ) (positive : 0 < δ) :
    definition_5_1_7 (1 / Real.sqrt 2 + δ)
      {z : ℂ | ∃ m n : ℤ, z.re = m ∧ z.im = n} := by
  refine ⟨by positivity, fun z => ⟨⟨round z.re, round z.im⟩, ⟨_, _, rfl, rfl⟩, ?_⟩⟩
  have square (x : ℝ) : (x - round x) * (x - round x) ≤ 1/4 := by
    obtain ⟨lower, upper⟩ := abs_le.mp (abs_sub_round x)
    nlinarith
  have half : (1 / Real.sqrt 2)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ positive)
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, half]
  exact (add_le_add (square z.re) (square z.im)).trans (by norm_num)
abbrev RoundedGaussianIntegerNet := p181_l01

theorem definition_5_1_8 (X : Type*) [MetricSpace X] :
    TotallyBounded (univ : Set X) ↔ ∀ ε > 0, ∃ A : Set X, p180_l47 ε A := by
  rw [Metric.totallyBounded_iff]
  exact forall_congr' fun ε => forall_congr' fun positive =>
    exists_congr fun A => and_congr_right fun _ => (p180_l43 positive A).symm
abbrev FiniteNetsAtEveryScale := @definition_5_1_8

theorem p181_l04 (S : Set X) : TotallyBounded S ↔ TotallyBounded (univ : Set S) := by
  simpa using totallyBounded_image_iff (s := (univ : Set S))
    (isometry_subtype_coe (s := S)).isUniformInducing
abbrev TotallyBoundedInducedSpace := @p181_l04

theorem example_5_1_9_i {a b : ℝ} {I : Set ℝ} (within : I ⊆ Icc a b) :
    TotallyBounded I := isCompact_Icc.totallyBounded.subset within
abbrev BoundedIntervalNets := @example_5_1_9_i

def grid (a b : ℝ) (n j : ℕ) := a + (j : ℝ) * ((b-a) / n)

theorem p181_l08_counterexample :
    ((1 : ℝ) - 0)/2 < (1 : ℕ) ∧
      ¬ Icc (0 : ℝ) 1 ⊆ ⋃ j ∈ Ico 1 (1 : ℕ), ball (grid 0 1 1 j) 2 := by
  refine ⟨by norm_num, fun covered => ?_⟩
  obtain ⟨j, member, _⟩ := mem_iUnion₂.mp (covered (left_mem_Icc.mpr zero_le_one))
  exact (not_lt_of_ge member.1) member.2
abbrev OneCellHasNoInteriorGridPoint := p181_l08_counterexample

-- `enough` added because of Errata Vasudeva-038.
theorem p181_l08_corrected {a b ε : ℝ} (ordered : a < b) (positive : 0 < ε)
    {n : ℕ} (enough : 2 ≤ n) (fine : (b-a)/ε < n)
    {A : Set ℝ} (chosen : ∀ k : ℕ, k < n → grid a b n k ∈ A ∨ grid a b n (k+1) ∈ A) :
    ∀ x ∈ Icc a b, ∃ y ∈ A, dist x y < ε := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mesh : (b-a)/n < ε := (div_lt_iff₀ npos).mpr
    (by linarith [(div_lt_iff₀ positive).mp fine])
  have ends : grid a b n n = b := by unfold grid; field_simp; ring
  intro x inside
  have crosses : ∃ j : ℕ, j < n ∧ x ≤ grid a b n (j+1) :=
    ⟨n-1, by omega, by rw [Nat.sub_add_cancel (by omega), ends]; exact inside.2⟩
  let k := Nat.find crosses
  obtain ⟨before, upper⟩ := Nat.find_spec crosses
  have lower : grid a b n k ≤ x := by
    by_cases first : k = 0
    · simpa [first, grid] using inside.1
    by_contra! smaller
    exact Nat.find_min crosses (show k-1 < Nat.find crosses from Nat.sub_lt
      (Nat.pos_of_ne_zero first) one_pos)
      ⟨by change k < n at before; omega, by rw [Nat.sub_add_cancel (by omega)]; exact smaller.le⟩
  have width : grid a b n (k+1) - grid a b n k < ε := by
    unfold grid
    push_cast
    linarith
  change x ≤ grid a b n (k+1) at upper
  rcases chosen k before with left | right
  · exact ⟨_, left, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  · exact ⟨_, right, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
abbrev GridEndpointSelection := @p181_l08_corrected

theorem p181_l31 {a b ε : ℝ} (ordered : a < b) (positive : 0 < ε)
    {n : ℕ} (enough : 2 ≤ n) (fine : (b-a)/ε < n) :
    let A := grid a b n '' Ico 1 n
    A.Finite ∧ A ⊆ Ioo a b ∧ ∀ x ∈ Icc a b, ∃ y ∈ A, dist x y < ε := by
  intro A
  have npos : 0 < n := by omega
  refine ⟨(finite_Ico _ _).image _, ?_, p181_l08_corrected ordered positive enough fine ?_⟩
  · rintro _ ⟨j, ⟨start, last⟩, rfl⟩
    have jpos : 0 < j := start
    have width : 0 < (b-a)/n := div_pos (sub_pos.mpr ordered) (by positivity)
    have total : (n : ℝ) * ((b-a)/n) = b-a := by field_simp
    have smaller := mul_lt_mul_of_pos_right (show (j : ℝ) < n by exact_mod_cast last) width
    exact ⟨lt_add_of_pos_right _ (by positivity), by unfold grid; linarith⟩
  · intro k before
    by_cases first : k = 0
    · exact Or.inr ⟨k+1, ⟨by omega, by omega⟩, rfl⟩
    exact Or.inl ⟨k, ⟨by omega, before⟩, rfl⟩
abbrev FiniteInteriorGrid := @p181_l31

theorem p182_l03 (inside : T ⊆ S) (bounded : TotallyBounded S) : TotallyBounded T :=
  bounded.subset inside
abbrev SubsetsInheritTotalBoundedness := @p182_l03

theorem p182_l05 {A : Set X} (finite : A.Finite) {ε : ℝ}
    (covers : S ⊆ ⋃ a ∈ A, ball a (ε/2)) :
    ∃ B ⊆ S, B.Finite ∧ S ⊆ ⋃ b ∈ B, ball b ε := by
  let used := {a ∈ A | (S ∩ ball a (ε/2)).Nonempty}
  have finiteUsed : used.Finite := finite.subset fun _ member => member.1
  letI := finiteUsed.fintype
  choose representative member using fun a : used => a.property.2
  refine ⟨range representative, range_subset_iff.mpr fun a => (member a).1, finite_range _, ?_⟩
  intro x inside
  obtain ⟨a, selected, near⟩ := mem_iUnion₂.mp (covers inside)
  let center : used := ⟨a, selected, x, inside, near⟩
  have other : dist (representative center) a < ε/2 := (member center).2
  refine mem_iUnion₂.mpr ⟨_, mem_range_self center, mem_ball.mpr ?_⟩
  linarith [dist_triangle x a (representative center), dist_comm a (representative center),
    mem_ball.mp near]
abbrev RecenterFiniteHalfNetsInsideSubset := @p182_l05

theorem proposition_5_1_10 (bounded : TotallyBounded S) : IsBounded S := bounded.isBounded
abbrev TotallyBoundedImpliesBounded := @proposition_5_1_10

theorem p182_l14 {A : Set X} (finite : A.Finite) {ε : ℝ} (positive : 0 < ε)
    (covers : ∀ x ∈ S, ∃ y ∈ A, dist x y < ε) : diam S ≤ diam A + 2*ε := by
  apply diam_le_of_forall_dist_le (by have := diam_nonneg (s := A); positivity)
  intro x left y right
  obtain ⟨a, memberA, nearA⟩ := covers x left
  obtain ⟨b, memberB, nearB⟩ := covers y right
  linarith [dist_le_diam_of_mem finite.isBounded memberA memberB,
    dist_triangle x a y, dist_triangle a b y, dist_comm y b]
abbrev DiameterFromNet := @p182_l14

theorem remark_5_1_11 [ProperSpace X] (S : Set X) : IsBounded S ↔ TotallyBounded S := by
  refine ⟨fun bounded => ?_, proposition_5_1_10⟩
  exact (isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_closure_of_isBounded bounded)).totallyBounded.subset subset_closure
abbrev EuclideanBoundedExactlyTotallyBounded := @remark_5_1_11

theorem theorem_5_1_12 (S : Set X) :
    TotallyBounded S ↔ ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) := by
  constructor
  · intro bounded u inside
    let embed : X → UniformSpace.Completion X := (↑)
    have compact := (bounded.image UniformSpace.Completion.coe_isometry.uniformContinuous).closure
      |>.isCompact_of_isClosed isClosed_closure
    obtain ⟨_, _, φ, increasing, limit⟩ := compact.tendsto_subseq
      (fun n => subset_closure (mem_image_of_mem embed (inside n)))
    refine ⟨φ, increasing, Metric.cauchySeq_iff.mpr ?_⟩
    simpa only [Function.comp_apply, embed, UniformSpace.Completion.dist_eq] using
      Metric.cauchySeq_iff.mp limit.cauchySeq
  · intro subsequences
    rw [Metric.totallyBounded_iff]
    intro ε positive
    by_contra! impossible
    have chooseNew (A : Set X) (finite : A.Finite) :
        ∃ x, x ∈ S ∧ ∀ y ∈ A, ε ≤ dist x y := by
      obtain ⟨x, inside, outside⟩ := not_subset.mp (impossible A finite)
      exact ⟨x, inside, fun y member => le_of_not_gt fun near =>
        outside (mem_iUnion₂.mpr ⟨y, member, mem_ball.mpr near⟩)⟩
    obtain ⟨u, separated⟩ := Set.seq_of_forall_finite_exists
      (P := fun x A => x ∈ S ∧ ∀ y ∈ A, ε ≤ dist x y) chooseNew
    obtain ⟨φ, increasing, cauchy⟩ := subsequences u fun n => (separated n).1
    obtain ⟨N, near⟩ := Metric.cauchySeq_iff.mp cauchy ε positive
    exact (separated (φ (N+1))).2 _ (mem_image_of_mem u (show φ N ∈ Iio (φ (N+1))
      from increasing (Nat.lt_succ_self _))) |>.not_gt (near (N+1) N.le_succ N le_rfl)
abbrev CauchySubsequenceTest := @theorem_5_1_12

theorem proposition_5_1_13 (X : Type*) [MetricSpace X] [CompactSpace X] :
    TotallyBounded (univ : Set X) := isCompact_univ.totallyBounded
abbrev CompactSpacesTotallyBounded := @proposition_5_1_13

theorem corollary_5_1_14 (X : Type*) [MetricSpace X] [CompactSpace X] :
    TopologicalSpace.SeparableSpace X := inferInstance
abbrev CompactMetricSpacesSeparable := @corollary_5_1_14

theorem p183_l63 (A : ℕ → Set X) (nets : ∀ n, p180_l47 (stepRadius n) (A n)) :
    (⋃ n, A n).Countable ∧ Dense (⋃ n, A n) := by
  refine ⟨countable_iUnion fun n => (nets n).1.countable, fun x =>
    Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  obtain ⟨n, small⟩ := smallRadius positive
  obtain ⟨y, member, near⟩ := (nets n).2.2 x
  exact ⟨y, mem_iUnion.mpr ⟨n, member⟩, near.trans small⟩
abbrev CountableDenseUnionOfNets := @p183_l63

theorem proposition_5_1_15 (X : Type*) [MetricSpace X] [CompactSpace X] : CompleteSpace X :=
  inferInstance
abbrev CompactSpacesComplete := @proposition_5_1_15

theorem theorem_5_1_16 [CompleteSpace X] (bounded : TotallyBounded (univ : Set X)) :
    CompactSpace X := isCompact_univ_iff.mp (bounded.isCompact_of_isClosed isClosed_univ)
abbrev CompleteSpacesWithFiniteNets := @theorem_5_1_16

theorem theorem_5_1_17 (X : Type*) [MetricSpace X] :
    CompactSpace X ↔ CompleteSpace X ∧ TotallyBounded (univ : Set X) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    completeSpace_iff_isComplete_univ, and_comm]
abbrev CompleteTotallyBoundedCriterion := @theorem_5_1_17

end Vasudeva.MetricSpaces.Chapter05
