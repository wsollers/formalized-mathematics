import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences

/-! §11.7, PDF 698–700. The extension of a map outside its domain `E` plays
no role. The sequence index `0` represents the first term. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

variable {n m k : ℕ} {E : Set (Rn n)} {x : Rn n}

theorem definition_11_39 (f : Rn n → Rn m) (_hx : x ∈ E) :
    ContinuousWithinAt f E x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃z⦄, z ∈ E → ‖z - x‖ < δ → ‖f z - f x‖ < ε := by
  simp only [Metric.continuousWithinAt_iff, dist_eq_norm]

abbrev EuclideanContinuityAtADomainPoint := @definition_11_39

theorem p698_l11 (f : Rn n → Rn m) (_hx : x ∈ E)
    (hi : ¬ AccPt x (Filter.principal E)) : ContinuousWithinAt f E x :=
  continuousWithinAt_of_not_accPt hi

abbrev EveryMapIsContinuousAtAnIsolatedDomainPoint := @p698_l11

theorem p698_l12 (f : Rn n → Rn m) (_hx : x ∈ E) (_ha : AccPt x (Filter.principal E)) :
    ContinuousWithinAt f E x ↔ Tendsto f (𝓝[E \ {x}] x) (𝓝 (f x)) :=
  continuousWithinAt_sdiff_self.symm

abbrev ContinuityAtAnAccumulationPointByDeletedLimit := @p698_l12

theorem p698_l16 (f : Rn n → Rn m) (hx : x ∈ E) :
    ContinuousWithinAt f E x ↔ ∀ u : ℕ → Rn n, (∀ j, u j ∈ E) →
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x)) := by
  constructor
  · intro h u hu ht
    exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
  · intro h
    rw [ContinuousWithinAt, tendsto_nhdsWithin_iff_subtype hx, tendsto_nhds_iff_seq_tendsto]
    intro u hu
    exact h (fun j => (u j : Rn n)) (fun j => (u j).property)
      (continuous_subtype_val.continuousAt.tendsto.comp hu)

abbrev EuclideanContinuityByDomainSequences := @p698_l16

theorem p698_l20 (f : Rn n → Rn m) (_hx : x ∈ E) :
    ContinuousWithinAt f E x ↔
      ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' (U ∩ E) ⊆ V := by
  simp only [ContinuousWithinAt, tendsto_def, mem_nhdsWithin_iff_exists_mem_nhds_inter,
    image_subset_iff]

abbrev EuclideanContinuityByNeighborhoodImages := @p698_l20

theorem exercise_11_7_1 (f : Rn n → Rn m) (hx : x ∈ E) :
    let C := ContinuousWithinAt f E x
    (C ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃z⦄, z ∈ E → ‖z - x‖ < δ → ‖f z - f x‖ < ε) ∧
    (C ↔ ∀ u : ℕ → Rn n, (∀ j, u j ∈ E) →
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x))) ∧
    (C ↔ ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' (U ∩ E) ⊆ V) ∧
    (C ↔ ¬ AccPt x (Filter.principal E) ∨
      (AccPt x (Filter.principal E) ∧ Tendsto f (𝓝[E \ {x}] x) (𝓝 (f x)))) := by
  refine ⟨definition_11_39 f hx, p698_l16 f hx, p698_l20 f hx, ?_⟩
  constructor
  · intro h
    by_cases ha : AccPt x (Filter.principal E)
    · exact Or.inr ⟨ha, (p698_l12 f hx ha).mp h⟩
    · exact Or.inl ha
  · rintro (hi | ⟨ha, ht⟩)
    · exact p698_l11 f hx hi
    · exact (p698_l12 f hx ha).mpr ht

abbrev EquivalentEuclideanPointContinuityTests := @exercise_11_7_1

abbrev p698_l22 := @exercise_11_7_1

abbrev EuclideanContinuityCriteriaAgree := @p698_l22

abbrev definition_11_40 (f : Rn n → Rn m) (E : Set (Rn n)) : Prop := ContinuousOn f E

abbrev EuclideanContinuityOnADomain := @definition_11_40

theorem theorem_11_41 (f : Rn n → Rn m) (E : Set (Rn n)) :
    (ContinuousOn f E ↔ ∀ (V : Set (Rn m)), IsOpen V →
      ∃ U : Set (Rn n), IsOpen U ∧ f ⁻¹' V ∩ E = U ∩ E) ∧
    (IsOpen E → (ContinuousOn f E ↔ ∀ V, IsOpen V → IsOpen (E ∩ f ⁻¹' V))) :=
  ⟨continuousOn_iff', fun hE => continuousOn_open_iff hE⟩

abbrev EuclideanContinuityByRelativeOpenPreimages := @theorem_11_41

theorem exercise_11_7_3 (f : Rn n → Rn m) (E : Set (Rn n)) :
    (ContinuousOn f E ↔ ∀ (V : Set (Rn m)), IsOpen V →
      ∃ U : Set (Rn n), IsOpen U ∧ f ⁻¹' V ∩ E = U ∩ E) ∧
    (IsOpen E → (ContinuousOn f E ↔ ∀ V, IsOpen V → IsOpen (E ∩ f ⁻¹' V))) :=
  theorem_11_41 f E

abbrev ProveTheRelativeOpenPreimageCriterion := @exercise_11_7_3

theorem exercise_11_7_4 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Rn n → Y} (a : ℝ) (hf : ContinuousWithinAt f E x) (hg : ContinuousWithinAt g E x) :
    ContinuousWithinAt (fun z => f z + g z) E x ∧ ContinuousWithinAt (fun z => a • f z) E x :=
  ⟨hf.add hg, (continuousWithinAt_const (b := a)).smul hf⟩

abbrev EuclideanContinuityOfSumsAndScalarMultiples := @exercise_11_7_4

theorem p699_l10 {f g : Rn n → Rn m} (a : ℝ)
    (hf : ContinuousWithinAt f E x) (hg : ContinuousWithinAt g E x) :
    ContinuousWithinAt (fun z => f z + g z) E x ∧
    ContinuousWithinAt (fun z => a • f z) E x ∧
    ContinuousWithinAt (fun z => ⟪f z, g z⟫_ℝ) E x :=
  ⟨(exercise_11_7_4 a hf hg).1, (exercise_11_7_4 a hf hg).2, hf.inner hg⟩

abbrev EuclideanSumScalingAndDotProductContinuity := @p699_l10

theorem p699_l13 (f : Rn n → Rn m) (E : Set (Rn n)) (x : Rn n) :
    ContinuousWithinAt f E x ↔ ∀ i : Fin m, ContinuousWithinAt (fun z => f z i) E x :=
  ((PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).comp_continuousWithinAt_iff f E x).trans
    continuousWithinAt_pi

abbrev VectorContinuityByOutputCoordinates := @p699_l13

/-- Change input and output norms independently; `p,q = 1,2,∞` give the
book's sum, Euclidean and maximum norms. The homeomorphisms preserve all coordinates. -/
theorem exercise_11_7_2 (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Rn n → Rn m) (E : Set (Rn n)) (x : Rn n) :
    let i := (PiLp.homeomorph p (fun _ : Fin n => ℝ)).trans
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm
    let j := (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).trans
      (PiLp.homeomorph q (fun _ : Fin m => ℝ)).symm
    ContinuousWithinAt f E x ↔ ContinuousWithinAt (j ∘ f ∘ i) (i ⁻¹' E) (i.symm x) := by
  intro i j
  rw [← j.comp_continuousWithinAt_iff]
  constructor
  · intro h
    have hc : ContinuousWithinAt f E (i (i.symm x)) := by
      rw [i.apply_symm_apply]
      exact h
    exact hc.comp i.continuous.continuousWithinAt (fun _ hz => hz)
  · intro h
    have hm : MapsTo i.symm E (i ⁻¹' E) := by
      intro z hz
      exact show i (i.symm z) ∈ E by rwa [i.apply_symm_apply]
    have hc := h.comp i.symm.continuous.continuousWithinAt hm
    simpa only [Function.comp_def, i.apply_symm_apply] using hc

abbrev ContinuityIsIndependentOfFiniteDimensionalLpNorms := @exercise_11_7_2

theorem exercise_11_7_5 {F : Set (Rn m)} {f : Rn n → Rn m} {g : Rn m → Rn k}
    (hf : ContinuousOn f E) (hg : ContinuousOn g F) (h : MapsTo f E F) :
    ContinuousOn (g ∘ f) E :=
  hg.comp hf h

abbrev ComposeContinuousMapsBetweenEuclideanDomains := @exercise_11_7_5

end Bruckner.ElementaryRealAnalysis.Chapter11
