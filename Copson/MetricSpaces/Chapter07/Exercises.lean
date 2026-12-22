import Copson.MetricSpaces.Chapter07.Mappings
import Copson.MetricSpaces.Chapter05.Separation
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function Filter Topology Metric
namespace Copson.MetricSpaces.Chapter07

variable {X Y Z : Type*}

theorem exercise_7_1 {f : X → Y} {g : Y → X} (onto : Surjective (g ∘ f))
    (one : Injective (f ∘ g)) : Bijective f ∧ Bijective g := by
  have gOnto : Surjective g := fun x => by
    obtain ⟨z, value⟩ := onto x
    exact ⟨f z, value⟩
  have gOne : Injective g := fun _ _ equal => one (congrArg f equal)
  refine ⟨⟨?_, ?_⟩, gOne, gOnto⟩
  · intro x y same
    obtain ⟨u, rfl⟩ := gOnto x
    obtain ⟨v, rfl⟩ := gOnto y
    exact congrArg g (one same)
  · intro y
    obtain ⟨x, value⟩ := onto (g y)
    exact ⟨x, gOne value⟩
abbrev OppositeCompositesForceBijections := @exercise_7_1

abbrev exercise_7_2_identity (X : Type*) := @id X
abbrev IdentityMapping := exercise_7_2_identity

theorem exercise_7_2_i (f : X → X) : f ∘ id = f ∧ id ∘ f = f := ⟨rfl, rfl⟩
abbrev IdentityOnBothSides := @exercise_7_2_i

theorem exercise_7_2_ii {f : X → X} (bijective : Bijective f) :
    let inverse := (Equiv.ofBijective f bijective).symm
    f ∘ inverse = id ∧ inverse ∘ f = id :=
  ⟨funext (Equiv.ofBijective f bijective).apply_symm_apply,
    funext (Equiv.ofBijective f bijective).symm_apply_apply⟩
abbrev InverseCompositions := @exercise_7_2_ii

theorem exercise_7_2_iii {f g : X → X} (bijective : Bijective f)
    (inverse : f ∘ g = id ∧ g ∘ f = id) : g = (Equiv.ofBijective f bijective).symm := by
  funext x
  exact bijective.1 ((congrFun inverse.1 x).trans
    ((Equiv.ofBijective f bijective).apply_symm_apply x).symm)
abbrev InverseMappingUnique := @exercise_7_2_iii

variable [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {f : X → Y} {A B : Set X}

theorem exercise_7_3 : Continuous f ↔ ∀ U : Set Y, closure (f ⁻¹' U) ⊆ f ⁻¹' closure U := by
  constructor
  · exact fun regular U => closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage regular)
  · intro inclusion
    refine continuous_iff_isClosed.mpr fun U closed => isClosed_of_closure_subset ?_
    simpa only [closed.closure_eq] using inclusion U
abbrev ContinuityByInverseImagesOfClosures := @exercise_7_3

theorem exercise_7_4 : Continuous f ↔ ∀ U : Set Y, f ⁻¹' interior U ⊆ interior (f ⁻¹' U) :=
  continuous_iff_preimage_interior_subset_interior_preimage
abbrev ContinuityByInverseImagesOfInteriors := @exercise_7_4

theorem exercise_7_5_open (first : IsOpen A) (second : IsOpen B)
    (onFirst : ContinuousOn f A) (onSecond : ContinuousOn f B) : ContinuousOn f (A ∪ B) :=
  onFirst.union_of_isOpen onSecond first second
abbrev GlueOpenPair := @exercise_7_5_open

theorem exercise_7_5_closed (first : IsClosed A) (second : IsClosed B)
    (onFirst : ContinuousOn f A) (onSecond : ContinuousOn f B) : ContinuousOn f (A ∪ B) :=
  onFirst.union_of_isClosed onSecond first second
abbrev GlueClosedPair := @exercise_7_5_closed

theorem exercise_7_5_i {ι : Type*} [Infinite ι] (pieces : ι → Set X)
    (opened : ∀ i, IsOpen (pieces i)) (regular : ∀ i, ContinuousOn f (pieces i)) :
    ContinuousOn f (⋃ i, pieces i) := ContinuousOn.iUnion_of_isOpen regular opened
abbrev GlueInfiniteOpenFamily := @exercise_7_5_i

theorem exercise_7_5_ii :
    ∃ (pieces : ℝ → Set ℝ) (jump : ℝ → ℝ), Injective pieces ∧
      (∀ i, IsClosed (pieces i) ∧ ContinuousOn jump (pieces i)) ∧
      ¬ ContinuousOn jump (⋃ i, pieces i) := by
  let jump : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨fun i => {i}, jump, fun _ _ same => singleton_injective same,
    fun i => ⟨isClosed_singleton, continuousOn_singleton jump i⟩, ?_⟩
  rw [iUnion_of_singleton, continuousOn_univ]
  intro regular
  have opened := (isOpen_Ioi (a := (0 : ℝ))).preimage regular
  have isolated : IsOpen ({0} : Set ℝ) := by
    convert opened using 1
    ext x
    by_cases zero : x = 0 <;> simp [jump, zero]
  exact (dense_compl_singleton_iff_not_open.mp (dense_compl_singleton (0 : ℝ))) isolated
abbrev InfiniteClosedGluingFails := exercise_7_5_ii

theorem exercise_7_6_i {a : X} (adherent : a ∈ closure A) (regular : ContinuousAt f a) :
    f a ∈ closure (f '' A) := mem_closure_image regular adherent
abbrev ContinuousAtPreservesAdherence := @exercise_7_6_i

theorem exercise_7_6_ii : Continuous f ↔ ∀ A : Set X, f '' closure A ⊆ closure (f '' A) :=
  continuous_iff_image_closure_subset_closure_image
abbrev ContinuityByImagesOfClosures := @exercise_7_6_ii

theorem exercise_7_7 (bijective : Bijective f) :
    IsHomeomorph f ↔ ∀ A : Set X, f '' closure A = closure (f '' A) := by
  refine ⟨fun homeomorphism => homeomorphism.image_closure, fun exactImages =>
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨exercise_7_6_ii.mpr (fun A => (exactImages A).le), ?_, bijective⟩⟩
  intro A closed
  apply isClosed_of_closure_subset
  rw [← exactImages, closed.closure_eq]
abbrev HomeomorphismByClosureEquality := @exercise_7_7

def exercise_7_8_map (x : ℝ) := Real.exp (-(x ^ 2))
abbrev Gaussian := exercise_7_8_map

theorem exercise_7_8_continuous : Continuous Gaussian :=
  (continuous_id.pow 2).neg.rexp
abbrev ContinuousGaussian := exercise_7_8_continuous

theorem exercise_7_8_i : ∃ U : Set ℝ, IsOpen U ∧ ¬ IsOpen (Gaussian '' U) := by
  refine ⟨univ, isOpen_univ, fun opened => ?_⟩
  have attained : (1 : ℝ) ∈ Gaussian '' univ := ⟨0, trivial, by simp [Gaussian, exercise_7_8_map]⟩
  obtain ⟨radius, positive, inside⟩ := Metric.isOpen_iff.mp opened _ attained
  obtain ⟨x, _, value⟩ := inside (show 1 + radius / 2 ∈ ball (1 : ℝ) radius by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have bound : Gaussian x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  linarith
abbrev GaussianImageNeedNotBeOpen := exercise_7_8_i

theorem exercise_7_8_ii : ∃ F : Set ℝ, IsClosed F ∧ ¬ IsClosed (Gaussian '' F) := by
  refine ⟨univ, isClosed_univ, fun closed => ?_⟩
  have vanishes : Tendsto Gaussian atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))
  obtain ⟨x, _, zero⟩ := closed.mem_of_tendsto vanishes
    (Eventually.of_forall fun x => mem_image_of_mem _ (mem_univ x))
  exact (Real.exp_pos _).ne' zero
abbrev GaussianImageNeedNotBeClosed := exercise_7_8_ii

theorem exercise_7_8_iii : ∃ A : Set ℝ, Gaussian '' A ⊂ closure (Gaussian '' A) := by
  obtain ⟨F, _, notClosed⟩ := exercise_7_8_ii
  exact ⟨F, subset_closure, fun reverse => notClosed (isClosed_of_closure_subset reverse)⟩
abbrev GaussianImageProperInClosure := exercise_7_8_iii

theorem exercise_7_9_i {g : Y → Z} (first : Continuous f) (second : Continuous g) :
    Continuous (g ∘ f) := second.comp first
abbrev ContinuousComposition := @exercise_7_9_i

theorem exercise_7_9_ii {g : Y → Z} (first : UniformContinuous f) (second : UniformContinuous g) :
    UniformContinuous (g ∘ f) := second.comp first
abbrev UniformlyContinuousComposition := @exercise_7_9_ii

theorem exercise_7_10 {value : X → ℝ} {a : X} (opened : IsOpen A) (member : a ∈ A)
    (regular : ContinuousOn value A) (positive : 0 < value a) :
    ∃ radius > 0, ball a radius ⊆ A ∩ {x | 0 < value x} :=
  Metric.mem_nhds_iff.mp (inter_mem (opened.mem_nhds member)
    ((regular.continuousAt (opened.mem_nhds member)).preimage_mem_nhds (Ioi_mem_nhds positive)))
abbrev PositivityPersistsOnBall := @exercise_7_10

theorem exercise_7_11_i (_inhabited : A.Nonempty) : UniformContinuous (infDist · A) :=
  uniformContinuous_infDist_pt A
abbrev UniformPointSetDistance := @exercise_7_11_i

theorem exercise_7_11_ii (left : A.Nonempty) (right : B.Nonempty)
    (apart : Chapter05.Separated A B) :
    let U := {x | infDist x A < infDist x B}
    let V := {x | infDist x B < infDist x A}
    IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  refine ⟨isOpen_lt (continuous_infDist_pt A) (continuous_infDist_pt B),
    isOpen_lt (continuous_infDist_pt B) (continuous_infDist_pt A), ?_, ?_,
    disjoint_left.mpr fun x smaller larger =>
      lt_asymm (show infDist x A < infDist x B from smaller)
        (show infDist x B < infDist x A from larger)⟩
  · intro x member
    change infDist x A < infDist x B
    rw [infDist_zero_of_mem member]
    exact (infDist_pos_iff_notMem_closure right).mpr (disjoint_left.mp apart.1 member)
  · intro x member
    change infDist x B < infDist x A
    rw [infDist_zero_of_mem member]
    exact (infDist_pos_iff_notMem_closure left).mpr (disjoint_left.mp apart.2.symm member)
abbrev NearerRegionsSeparate := @exercise_7_11_ii

theorem exercise_7_11_iii (A B : Set X) : IsClosed {x | infDist x A = infDist x B} :=
  isClosed_eq (continuous_infDist_pt A) (continuous_infDist_pt B)
abbrev EquidistanceLocusClosed := @exercise_7_11_iii

theorem exercise_7_12 {value : EuclideanSpace ℝ (Fin 2) → ℝ} (regular : Continuous value) :
    IsClosed {point | value point = 0} := isClosed_eq regular continuous_const
abbrev ContinuousPlaneZeroLocusClosed := @exercise_7_12

end Copson.MetricSpaces.Chapter07
