import Wilansky.TopologyForAnalysis.Chapter09.Countable
import Wilansky.TopologyForAnalysis.Chapter06.Products

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace

private theorem indiscreteLarge (X : Type*) [Nonempty X] : @SecondInItself X ⊤ := by
  letI : TopologicalSpace X := ⊤
  haveI : IndiscreteTopology X := ⟨rfl⟩
  exact theorem_9_3_4

private theorem strictTop (X : Type*) [TopologicalSpace X] [T1Space X] [Nontrivial X] :
    (inferInstance : TopologicalSpace X) < ⊤ := by
  obtain ⟨x, y, apart⟩ := exists_pair_ne X
  apply lt_top_iff_ne_top.mpr
  intro equality
  have opened : IsOpen[⊤] ({x}ᶜ : Set X) := equality ▸ isClosed_singleton.isOpen_compl
  have full := ((isOpen_top_iff _).mp opened).resolve_left
    (show ({x}ᶜ : Set X).Nonempty from ⟨y, apart.symm⟩).ne_empty
  exact (show x ∈ ({x}ᶜ : Set X) by rw [full]; trivial) rfl

theorem problem_9_3_204_a : (inferInstance : TopologicalSpace ℝ) < ⊤ ∧
    @Dense ℝ ⊤ {0} ∧ IsNowhereDense ({0} : Set ℝ) := by
  refine ⟨strictTop _, (@dense_iff_inter_open ℝ ⊤ {0}).mpr ?_, (isClosed_isNowhereDense_iff_compl.mpr
    ⟨isClosed_singleton.isOpen_compl, dense_compl_singleton _⟩).2⟩
  intro U opened points
  rw [((isOpen_top_iff _).mp opened).resolve_left points.ne_empty]
  exact ⟨0, trivial, rfl⟩
abbrev RefinementTurnsDenseSetNowhereDense := problem_9_3_204_a

theorem problem_9_3_204_b : ⊥ < (inferInstance : TopologicalSpace ℝ) ∧
    IsNowhereDense ({0} : Set ℝ) ∧ ¬ @IsNowhereDense ℝ ⊥ {0} := by
  refine ⟨lt_of_le_not_ge bot_le (fun finer => not_isOpen_singleton (0:ℝ)
    (finer _ trivial)), problem_9_3_204_a.2.2, ?_⟩
  letI : TopologicalSpace ℝ := ⊥
  intro nowhere
  have member : (0:ℝ) ∈ interior (closure ({0} : Set ℝ)) :=
    interior_maximal subset_closure (show IsOpen ({0} : Set ℝ) from trivial) rfl
  rw [show interior (closure ({0} : Set ℝ)) = ∅ from nowhere] at member
  exact member
abbrev DiscreteRefinementGivesInterior := problem_9_3_204_b

theorem problem_9_3_204_c : ⊥ < (inferInstance : TopologicalSpace ℚ) ∧
    IsMeagre (univ : Set ℚ) ∧ @SecondInItself ℚ ⊥ := by
  refine ⟨lt_of_le_not_ge bot_le (fun finer => not_isOpen_singleton (0:ℚ)
    (finer _ trivial)), rationalSmall, ?_⟩
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  exact theorem_9_3_4
abbrev DiscreteRefinementMakesRationalsLarge := problem_9_3_204_c

theorem problem_9_3_204_d : (inferInstance : TopologicalSpace (ℚ × ℝ)) < ⊤ ∧
    @SecondInItself (ℚ × ℝ) ⊤ ∧ IsMeagre (univ : Set (ℚ × ℝ)) :=
  ⟨strictTop _, indiscreteLarge _, rationalSmall.preimage_of_isOpenMap continuous_fst isOpenMap_fst⟩
abbrev ProductRefinementMakesSpaceSmall := problem_9_3_204_d

theorem problem_9_3_204_e {X : Type*} {coarse fine : TopologicalSpace X}
    (refines : fine ≤ coarse) {S : Set X} (dense : @Dense X fine S) : @Dense X coarse S :=
  (@dense_iff_inter_open X coarse S).mpr fun U opened =>
    (@dense_iff_inter_open X fine S).mp dense U (refines _ opened)
abbrev DensityDescendsToCoarserTopology := @problem_9_3_204_e

theorem problem_9_3_204_f {X : Type*} {coarse fine : TopologicalSpace X}
    (refines : fine ≤ coarse) (crowded : ∀ x : X, ¬ IsOpen[fine] {x}) :
    ∀ x : X, ¬ IsOpen[coarse] {x} :=
  fun x opened => crowded x (refines _ opened)
abbrev NoIsolatedPointsDescends := @problem_9_3_204_f

theorem problem_9_3_204_g_counterexample : Countable ℚ ∧
    (inferInstance : TopologicalSpace ℚ) < ⊤ ∧ @SecondInItself ℚ ⊤ ∧
    T1Space ℚ ∧ ¬ SecondInItself ℚ :=
  ⟨inferInstance, strictTop _, indiscreteLarge _, inferInstance,
    fun large => large.elim (fun empty => empty.false 0) (fun notSmall => notSmall rationalSmall)⟩
abbrev CoarseIndiscreteTopologyDefeatsCountableClaim := problem_9_3_204_g_counterexample

-- The smaller topology is T1 because of Errata Wilansky-064.
theorem problem_9_3_204_g_corrected {X : Type*} [Countable X]
    {coarse fine : TopologicalSpace X} (refines : fine ≤ coarse)
    (separated : @T1Space X coarse) (large : @SecondInItself X coarse) :
    @SecondInItself X fine := by
  rcases large with empty | large
  · exact .inl empty
  right
  intro small
  have crowded : ∀ x : X, ¬ IsOpen[fine] {x} := by
    letI := fine
    intro x opened
    have tiny := small.preimage_of_isOpenMap continuous_subtype_val opened.isOpenMap_subtype_val
    haveI : BaireSpace (↥({x} : Set X)) := problem_9_3_14
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty tiny
  letI := coarse
  exact large (countableSmall countable_univ fun x _ => problem_9_3_204_f refines crowded x)
abbrev CountableLargeTOneSurvivesRefinement := @problem_9_3_204_g_corrected

theorem problem_9_3_204_h : Uncountable (ℚ × ℝ) ∧ T1Space (ℚ × ℝ) ∧
    @T1Space (ℚ × ℝ) .cofinite ∧ (inferInstance : TopologicalSpace (ℚ × ℝ)) < .cofinite ∧
    @SecondInItself (ℚ × ℝ) .cofinite ∧ IsMeagre (univ : Set (ℚ × ℝ)) := by
  have large : @SecondInItself (ℚ × ℝ) .cofinite := by
    letI : TopologicalSpace (ℚ × ℝ) := .cofinite
    haveI : BaireSpace (ℚ × ℝ) := (problem_9_3_112 _).mpr (.inr inferInstance)
    exact theorem_9_3_4
  have small := problem_9_3_204_d.2.2
  refine ⟨inferInstance, inferInstance, Chapter04.p067_l08 _, lt_of_le_of_ne ?_ ?_, large, small⟩
  · intro U opened
    rcases (Chapter02.example_2_1_3 U).mp opened with rfl | finite
    · exact isOpen_empty
    · exact isClosed_compl_iff.mp finite.isClosed
  · intro same
    rw [← same] at large
    exact large.elim (fun empty => empty.false (0,0)) fun notSmall => notSmall small
abbrev UncountableRefinementExample := problem_9_3_204_h

private def faces (I : Type*) := {x : I → unitInterval | ∃ i, x i = 1}

private theorem faceClosedThin {I : Type*} (i : I) :
    IsClosed {x : I → unitInterval | x i = 1} ∧
    IsNowhereDense {x : I → unitInterval | x i = 1} := by
  have crowded : Dense ({1}ᶜ : Set unitInterval) :=
    dense_compl_singleton_iff_not_open.mpr fun opened => by
      obtain ⟨V, openV, trace⟩ := isOpen_induced_iff.mp opened
      have member : (1:ℝ) ∈ V := show (1 : unitInterval) ∈ Subtype.val ⁻¹' V by
        rw [trace]; exact rfl
      obtain ⟨y, ⟨inside, positive⟩, below⟩ := mem_closure_iff.mp
        (show (1:ℝ) ∈ closure (Iio 1) by rw [closure_Iio]; exact mem_Iic.mpr le_rfl)
        _ (openV.inter (isOpen_Ioi (a := (0:ℝ)))) ⟨member, mem_Ioi.mpr zero_lt_one⟩
      have same : (⟨y, positive.le, below.le⟩ : unitInterval) = 1 := by
        change _ ∈ ({1} : Set unitInterval); rw [← trace]; exact inside
      exact below.ne (congrArg Subtype.val same)
  exact isClosed_isNowhereDense_iff_compl.mpr
    ⟨(isClosed_eq (continuous_apply i) continuous_const).isOpen_compl,
      crowded.preimage (isOpenMap_eval i)⟩

theorem problem_9_3_119_counterexample :
    IsMeagre (faces ℕ) ∧ ¬ ResidualSet (faces ℕ) := by
  have small : IsMeagre (faces ℕ) := by
    rw [show faces ℕ = ⋃ i, {x : ℕ → unitInterval | x i = 1} by ext; simp [faces]]
    exact isMeagre_iUnion fun i => (faceClosedThin i).2.isMeagre
  exact ⟨small, fun large => not_isMeagre_of_mem_residual large small⟩
abbrev CountableCubeEndpointHitsMeagre := problem_9_3_119_counterexample

theorem problem_9_3_119_boxes {a : ℝ} (below : a < 1) :
    IsNowhereDense {x : ℕ → unitInterval | ∀ i, (x i).val ≤ a} := by
  let box := {x : ℕ → unitInterval | ∀ i, (x i).val ≤ a}
  have closed : IsClosed box := by
    rw [show box = ⋂ i, {x : ℕ → unitInterval | (x i).val ≤ a} by ext; simp [box]]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_subtype_val.comp (continuous_apply i)) continuous_const
  rw [closed.isNowhereDense_iff]
  apply eq_empty_iff_forall_notMem.mpr
  intro x inside
  have restricted := Chapter06.theorem_6_4_4 isOpen_interior
    (show (interior box).Nonempty from ⟨x, inside⟩)
  obtain ⟨i, full⟩ := restricted.infinite_compl.nonempty
  have onto : Function.eval i '' interior box = univ := not_not.mp full
  obtain ⟨y, member, endpoint⟩ := (show (1 : unitInterval) ∈ Function.eval i '' interior box by
    rw [onto]; trivial)
  have bound := (show y ∈ box from interior_subset member) i
  change y i = 1 at endpoint
  rw [endpoint] at bound
  exact below.not_ge bound
abbrev UniformlyLowerBoxesAreNowhereDense := @problem_9_3_119_boxes

-- The coordinates come arbitrarily close to 1 because of Errata Wilansky-061.
theorem problem_9_3_119_corrected :
    ResidualSet {x : ℕ → unitInterval | ∀ a : ℝ, a < 1 → ∃ i, a < (x i).val} := by
  let box (n : ℕ) := {x : ℕ → unitInterval | ∀ i, (x i).val ≤ 1 - Chapter02.reciprocal n}
  have small : IsMeagre (⋃ n, box n) := isMeagre_iUnion fun n =>
    (problem_9_3_119_boxes (sub_lt_self 1 (Chapter02.reciprocalPositive n))).isMeagre
  suffices IsMeagre {x : ℕ → unitInterval | ∀ a : ℝ, a < 1 → ∃ i, a < (x i).val}ᶜ by
    simpa only [IsMeagre, compl_compl] using this
  apply small.mono
  intro x failure
  change ¬ ∀ a : ℝ, a < 1 → ∃ i, a < (x i).val at failure
  push Not at failure
  obtain ⟨a, below, bound⟩ := failure
  obtain ⟨n, close⟩ := Chapter02.smallReciprocal (sub_pos.mpr below)
  exact mem_iUnion.mpr ⟨n, fun i => (bound i).trans (by linarith)⟩
abbrev ResidualSequencesApproachUpperEndpoint := problem_9_3_119_corrected

theorem problem_9_3_119_finite (I : Type*) [Finite I] : IsNowhereDense (faces I) := by
  let U (i : I) := {x : I → unitInterval | x i = 1}ᶜ
  have dense : Dense (⋂₀ range U) := (finite_range U).dense_sInter
    (forall_mem_range.mpr fun i => (faceClosedThin i).1.isOpen_compl)
    (forall_mem_range.mpr fun i => (isClosed_isNowhereDense_iff_compl.mp (faceClosedThin i)).2)
  have description : (faces I)ᶜ = ⋂₀ range U := by ext; simp [faces, U]
  exact (isClosed_isNowhereDense_iff_compl.mpr
    ⟨by rw [description, sInter_range]; exact isOpen_iInter_of_finite fun i =>
        (faceClosedThin i).1.isOpen_compl, by rwa [description]⟩).2
abbrev FiniteCubeEndpointHitsNowhereDense := problem_9_3_119_finite

theorem problem_9_3_202_counterexample :
    ∃ G : Set ℝ, IsOpen G ∧ ¬ Bornology.IsBounded G ∧
      ∀ n : ℕ, ¬ IsNowhereDense {x : ℝ | ∀ k : ℕ, k > n → (k:ℝ)*x ∉ G} := by
  refine ⟨Ioi 0, isOpen_Ioi, fun bounded => not_bddAbove_Ioi (0:ℝ) bounded.bddAbove, ?_⟩
  intro n nowhere
  have inside : Iio (0:ℝ) ⊆ {x : ℝ | ∀ k : ℕ, k > n → (k:ℝ)*x ∉ Ioi 0} :=
    fun x negative k _ => not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) (mem_Iio.mp negative).le)
  have hit := interior_maximal (inside.trans subset_closure) isOpen_Iio
    (show (-1:ℝ) ∈ Iio 0 by norm_num)
  unfold IsNowhereDense at nowhere
  rw [nowhere] at hit
  exact hit
abbrev PositiveRayMissedByAllNegativeMultiples := problem_9_3_202_counterexample

end Wilansky.TopologyForAnalysis.Chapter09
