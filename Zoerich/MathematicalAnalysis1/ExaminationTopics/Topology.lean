import Zoerich.MathematicalAnalysis1.Chapter07.Global
import Zoerich.MathematicalAnalysis1.Midterms.Entropy
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.Compact

namespace Zoerich.MathematicalAnalysis1.ExaminationTopics
noncomputable section
open Set Filter Topology

-- 576:32–33. The subtype metric is the restriction, with no rescaling.
theorem topic_2_1_11_metric {M : Type*} [MetricSpace M] (S : Set M) :
    (IsOpen S ↔ ∀ y ∈ S, ∃ r > 0, Metric.ball y r ⊆ S) ∧
    (IsClosed S ↔ IsOpen Sᶜ) ∧
    (∀ x, S ∈ 𝓝 x ↔ ∃ r > 0, Metric.ball x r ⊆ S) ∧
    ∀ y z : S, dist y z = dist (y : M) (z : M) :=
  ⟨Metric.isOpen_iff, isOpen_compl_iff.symm, fun _ => Metric.mem_nhds_iff, fun _ _ => rfl⟩
abbrev MetricTestsAndSubspaceDistance := @topic_2_1_11_metric

-- 576:33–34. A filter neighborhood contains an open neighborhood in the book's sense.
theorem topic_2_1_11_separation (X : Type*) [TopologicalSpace X] :
    (∀ (x : X) (S : Set X), S ∈ 𝓝 x ↔ ∃ U ⊆ S, IsOpen U ∧ x ∈ U) ∧
    (T2Space X ↔ Pairwise fun y z : X => ∃ U ∈ 𝓝 y, ∃ V ∈ 𝓝 z, Disjoint U V) :=
  ⟨fun _ _ => mem_nhds_iff, t2Space_iff_nhds⟩
abbrev NeighborhoodsAndHausdorffSeparation := @topic_2_1_11_separation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- 576:34–35. No closedness of the ambient subset S is required.
theorem topic_2_1_11_relative (S : Set X) (A : Set S) :
    (IsOpen A ↔ ∃ U : Set X, IsOpen U ∧ (Subtype.val : S → X) ⁻¹' U = A) ∧
    (IsClosed A ↔ ∃ F : Set X, IsClosed F ∧ (Subtype.val : S → X) ⁻¹' F = A) ∧
    (∀ x : S, x ∈ closure A ↔ ∀ U, IsOpen U → x ∈ U → (U ∩ A).Nonempty) ∧
    (∀ x : S, x ∈ closure A ↔ (x : X) ∈ closure (Subtype.val '' A)) :=
  ⟨isOpen_induced_iff (f := (Subtype.val : S → X)),
    isClosed_induced_iff (f := (Subtype.val : S → X)),
    fun _ => mem_closure_iff, fun _ => closure_subtype⟩
abbrev RelativeClosedSetsAndClosure := @topic_2_1_11_relative

-- 576:36–37. Compactness is intrinsic. Closedness in the ambient space needs separation.
theorem topic_2_1_12_invariance (e : X ≃ₜ Y) (K : Set X) :
    IsCompact (e '' K) ↔ IsCompact K := e.isCompact_image
abbrev CompactnessUnderHomeomorphism := @topic_2_1_12_invariance

theorem topic_2_1_12_closed {K : Set X} (hK : IsCompact K) :
    (T2Space X → IsClosed K) ∧
    ∀ A : Set K, IsClosed A → IsCompact ((Subtype.val : K → X) '' A) := by
  constructor
  · intro h
    letI : T2Space X := h
    exact hK.isClosed
  · letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact fun _ h => h.isCompact.image continuous_subtype_val
abbrev CompactAndRelativelyClosed := @topic_2_1_12_closed

-- 576:37. Reverse inclusion allows arbitrary nonempty nests, not only sequences.
theorem topic_2_1_12_nested [T2Space X] {ι : Type*} [Nonempty ι] (K : ι → Set X)
    (d : Directed (· ⊇ ·) K) (ne : ∀ i, (K i).Nonempty) (h : ∀ i, IsCompact (K i)) :
    (⋂ i, K i).Nonempty :=
  IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K d ne h
    (fun i => (h i).isClosed)
abbrev DirectedCompactIntersection := @topic_2_1_12_nested

-- 576:37–39. Centers in the finite grid must themselves belong to S.
theorem topic_2_1_12_grids {M : Type*} [MetricSpace M] (S : Set M) :
    (IsCompact S ↔ IsSeqCompact S) ∧
    (IsCompact S ↔ IsComplete S ∧ ∀ ε > 0, ∃ F, Midterms.midterm_3_9_grid S ε F) := by
  classical
  refine ⟨isCompact_iff_isSeqCompact, ?_⟩
  rw [isCompact_iff_totallyBounded_isComplete]
  constructor
  · rintro ⟨b, c⟩
    refine ⟨c, fun ε he => ?_⟩
    obtain ⟨T, sub, fin, cover⟩ := Metric.finite_approx_of_totallyBounded b ε he
    refine ⟨fin.toFinset, ?_, ?_⟩
    · simpa using sub
    · simpa using cover
  · rintro ⟨c, nets⟩
    refine ⟨Metric.totallyBounded_iff.mpr fun ε he => ?_, c⟩
    obtain ⟨F, _, cover⟩ := nets ε he
    exact ⟨↑F, F.finite_toSet, by simpa using cover⟩
abbrev CompactBySequencesOrCompleteGrids := @topic_2_1_12_grids

-- 576:40–41. Use Euclidean, not coordinate-maximum, norms on both vector spaces.
theorem topic_2_1_13_scalars_vectors (n : ℕ) :
    CompleteSpace ℝ ∧ CompleteSpace ℂ ∧ CompleteSpace (Chapter07.Point n) ∧
      CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
  ⟨inferInstance, inferInstance, Chapter07.p437_l52 n, inferInstance⟩
abbrev CompleteScalarsAndEuclideanTuples := @topic_2_1_13_scalars_vectors

theorem topic_2_1_13_uniform (a b : ℝ) :
    CompleteSpace C(Icc a b, ℝ) ∧
    ∀ u : ℕ → C(Icc a b, ℝ), CauchySeq u →
      ∃ f : C(Icc a b, ℝ), TendstoUniformly (fun n t => u n t) f atTop := by
  refine ⟨inferInstance, fun u h => ?_⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨f, ContinuousMap.tendsto_iff_tendstoUniformly.mp hf⟩
abbrev CompleteUniformIntervalFunctions := @topic_2_1_13_uniform

-- 576:42–43. These tests do not require either topology to be metrizable.
theorem topic_2_1_14_tests (f : X → Y) :
    (Continuous f ↔ ∀ x, ContinuousAt f x) ∧
    (Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U)) ∧
    (Continuous f ↔ ∀ F, IsClosed F → IsClosed (f ⁻¹' F)) :=
  ⟨continuous_iff_continuousAt, continuous_def, continuous_iff_isClosed⟩
abbrev TopologicalContinuityCriteria := @topic_2_1_14_tests

theorem topic_2_1_14_images {S : Set X} {f : X → Y} (hf : ContinuousOn f S) :
    (IsCompact S → IsCompact (f '' S)) ∧
    (IsConnected S → IsConnected (f '' S)) ∧
    (Chapter07.definition_7_2_9 S → Chapter07.definition_7_2_9 (f '' S)) := by
  refine ⟨fun h => h.image_of_continuousOn hf, fun h => h.image f hf, ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (h x hx y hy).map_continuousOn hf
abbrev CompactConnectedAndPathImages := @topic_2_1_14_images

-- 576:43–45. Only the attainment clause requires a nonempty compact set.
theorem topic_2_1_14_values {S : Set X} {f : X → ℝ} (hf : ContinuousOn f S) :
    (IsCompact S → Bornology.IsBounded (f '' S)) ∧
    (IsCompact S → S.Nonempty → (∃ x ∈ S, IsMinOn f S x) ∧ (∃ y ∈ S, IsMaxOn f S y)) ∧
    (IsPreconnected S → ∀ x ∈ S, ∀ y ∈ S, Icc (f x) (f y) ⊆ f '' S) :=
  ⟨fun h => (h.image_of_continuousOn hf).isBounded,
    fun h ne => ⟨h.exists_isMinOn ne hf, h.exists_isMaxOn ne hf⟩,
    fun h _ hx _ hy => h.intermediate_value hx hy hf⟩
abbrev TopologicalExtremeAndIntermediateValues := @topic_2_1_14_values

theorem topic_2_1_14_uniform {M N : Type*} [MetricSpace M] [MetricSpace N]
    {S : Set M} {f : M → N} (hs : IsCompact S) (hf : ContinuousOn f S) :
    UniformContinuousOn f S := hs.uniformContinuousOn_of_continuous hf
abbrev MetricCompactUniformContinuity := @topic_2_1_14_uniform

end
end Zoerich.MathematicalAnalysis1.ExaminationTopics
