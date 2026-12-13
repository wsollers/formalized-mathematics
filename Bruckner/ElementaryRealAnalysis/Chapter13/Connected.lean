import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuityDistance
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Lemmas

/-! §13.6, Exercises 37–39. The book assumes metric spaces nonempty.
For subsets, absence of a separation also makes sense for the empty set. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter11

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_13_6_37_definition (X : Type*) [MetricSpace X] [Nonempty X] :
    ConnectedSpace X ↔
      ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
        Disjoint U V ∧ univ = U ∪ V := by
  rw [connectedSpace_iff_univ]
  constructor
  · rintro h ⟨U, V, hu, hv, ⟨x, hx⟩, ⟨y, hy⟩, hd, he⟩
    obtain ⟨z, _, hzu, hzv⟩ := h.isPreconnected U V hu hv he.subset
      ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
    exact Set.disjoint_left.mp hd hzu hzv
  · intro h
    refine ⟨univ_nonempty, isClopen_univ.isPreconnected_iff.mpr ?_⟩
    exact fun U V hu hv hx hy hd he =>
      h ⟨U, V, hu.isOpen, hv.isOpen, hx, hy, hd, he⟩

abbrev ConnectedIffNoOpenPartition := @exercise_13_6_37_definition

/-- Note 323: pass between the Euclidean ambient formulation and the subspace. -/
theorem note_323 {n : ℕ} (S : Set (Rn n)) :
    PreconnectedSpace S ↔ ¬ ∃ U V, SeparateInEuclideanSpace S U V :=
  isPreconnected_iff_preconnectedSpace.symm.trans (definition_11_50 S)

abbrev EuclideanSubspaceSeparationCriterion := @note_323

theorem exercise_13_6_37_a_counterexample :
    ∃ f : ℝ → ({0, 1} : Set ℝ), Continuous f ∧ ConnectedSpace ℝ ∧
      ¬ ConnectedSpace ({0, 1} : Set ℝ) := by
  refine ⟨fun _ => ⟨0, by simp⟩, continuous_const, inferInstance, ?_⟩
  intro h
  have hi := isPreconnected_iff_ordConnected.mp
    (isConnected_iff_connectedSpace.mpr h).isPreconnected
  have hm : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
    hi.out' (x := 0) (y := 1) (by simp) (by simp) (by constructor <;> norm_num)
  norm_num at hm

abbrev ConstantMapToDisconnectedCodomain := exercise_13_6_37_a_counterexample

theorem exercise_13_6_37_a_corrected [ConnectedSpace X] {f : X → Y} (hf : Continuous f) :
    IsConnected (range f) ∧ (Function.Surjective f → ConnectedSpace Y) :=
  ⟨isConnected_range hf, fun hs => hs.connectedSpace hf⟩

abbrev ConnectedImageAndSurjectiveCodomain := @exercise_13_6_37_a_corrected

theorem exercise_13_6_37_b (e : X ≃ₜ Y) : ConnectedSpace X ↔ ConnectedSpace Y :=
  e.connectedSpace_iff

abbrev HomeomorphismsPreserveConnectedness := @exercise_13_6_37_b

theorem exercise_13_6_37_c (S : Set ℝ) :
    ConnectedSpace S ↔ S.Nonempty ∧ OrdConnected S := by
  rw [← isConnected_iff_connectedSpace, IsConnected, isPreconnected_iff_ordConnected]

abbrev ConnectedRealSubspacesAreNonemptyIntervals := exercise_13_6_37_c

theorem note_324 [ConnectedSpace X] {a b : X} (hab : a ≠ b) :
    ∃ f : X → ℝ, Continuous f ∧ f a ≠ f b ∧ ¬ (range f).Countable := by
  let f := fun x => Metric.infDist x {a}
  have hc : Continuous f := exercise_13_6_11_b _
  have hb : 0 < f b := by
    change b ∈ {x | 0 < Metric.infDist x {a}}
    rw [exercise_13_6_11_d (singleton_nonempty a), isClosed_singleton.isOpen_compl.interior_eq]
    exact hab.symm
  have hn : f a ≠ f b := ((Metric.infDist_zero_of_mem (mem_singleton a)).trans_lt hb).ne
  refine ⟨f, hc, hn, fun h => hn ?_⟩
  exact h.isTotallyDisconnected _ (Subset.refl _) (isPreconnected_range hc)
    (mem_range_self a) (mem_range_self b)

abbrev NonconstantDistanceHasUncountableRange := @note_324

theorem exercise_13_6_38 (X : Type*) [MetricSpace X] [ConnectedSpace X] :
    (∃! x : X, True) ∨ ¬ Countable X := by
  rcases subsingleton_or_nontrivial X with hs | ht
  · obtain ⟨a⟩ := ‹ConnectedSpace X›.toNonempty
    exact Or.inl ⟨a, trivial, fun _ _ => hs.elim _ _⟩
  · obtain ⟨a, b, hab⟩ := ht.exists_pair_ne
    obtain ⟨f, _, _, hf⟩ := note_324 hab
    right
    intro h
    exact hf (countable_range f)

abbrev ConnectedMetricSingletonOrUncountable := @exercise_13_6_38

theorem exercise_13_6_39 (X : Type*) [MetricSpace X] [Nonempty X] :
    ConnectedSpace X ↔
      ∀ f : X → ℝ, Continuous f → ∀ a b, Icc (f a) (f b) ⊆ range f := by
  constructor
  · intro hX f hf a b
    exact intermediate_value_univ a b hf
  · intro h
    refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun U hu => ?_⟩
    by_cases he : U = ∅
    · exact Or.inl he
    right
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr he
    apply eq_univ_of_forall
    intro a
    by_contra ha
    let f := U.indicator (fun _ => (1 : ℝ))
    have hc : Continuous f := hu.continuous_indicator continuous_const
    obtain ⟨x, hx⟩ := h f hc a b (show (1 / 2 : ℝ) ∈ Icc (f a) (f b) by
      constructor <;> norm_num [f, ha, hb])
    by_cases hu' : x ∈ U <;> norm_num [f, hu'] at hx

abbrev ConnectedIffEveryContinuousRealMapHasIVP := @exercise_13_6_39

end Bruckner.ElementaryRealAnalysis.Chapter13
