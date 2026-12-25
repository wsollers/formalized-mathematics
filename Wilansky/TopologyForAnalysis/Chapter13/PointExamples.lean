import Wilansky.TopologyForAnalysis.Chapter13.WeakCompactness
import Wilansky.TopologyForAnalysis.Chapter08.Extensions
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X]

theorem problem_13_4_1_singleton {Y : Type*} [MetricSpace Y] [CompactSpace Y] (S : Set Y) :
    (IsCompact S ↔ IsCountablyCompact S) ∧ (IsCompact S ↔ IsSeqCompact S) := by
  let code := fun y : Y => fun _ : Unit => y
  have inducing : IsInducing code := (show Function.LeftInverse (fun f => f ()) code
    from fun _ => rfl).isEmbedding (continuous_apply ())
      (continuous_pi fun _ => continuous_id) |>.isInducing
  rw [inducing.isCompact_iff,inducing.isCountablyCompact_iff,inducing.isSeqCompact_iff]
  exact theorem_13_4_3_a (by rintro _ ⟨y,_,rfl⟩; exact continuous_const)
abbrev SingletonDomainCompactMetricCase := @problem_13_4_1_singleton -- 317:32-34 | The singleton-domain argument directly covers subspaces of compact metric spaces.
theorem problem_13_4_1_general (M : Type*) [PseudoMetricSpace M] :
    (CompactSpace M ↔ CountablyCompactSpace M) ∧ (CountablyCompactSpace M ↔ SeqCompactSpace M) := by
  have reduce (countable : CountablyCompactSpace M) : CompactSpace M ∧ SeqCompactSpace M := by
    haveI := (Chapter07.lemma_7_2_2 (Chapter07.lemma_7_2_1 (M := M))).1
    have compact := (isCountablyCompact_univ_iff.mpr countable).isCompact
    haveI := isCompact_univ_iff.mp compact
    haveI : CompactSpace (SeparationQuotient M) :=
      SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
    have induce : IsInducing (SeparationQuotient.mk : M → SeparationQuotient M) :=
      SeparationQuotient.isInducing_mk
    refine ⟨inferInstance,isSeqCompact_univ_iff.mp (induce.isSeqCompact_iff.mpr ?_)⟩
    exact (problem_13_4_1_singleton _).2.mp (induce.isCompact_iff.mp compact)
  exact ⟨⟨fun _ => inferInstance,fun h => (reduce h).1⟩,
    ⟨fun h => (reduce h).2,fun _ => inferInstance⟩⟩
abbrev PseudometricCompactnessEquivalence := @problem_13_4_1_general -- 317:32-34 | Total boundedness gives a countable base in the countably compact case; apply the singleton test to the compact metric separation quotient. | SeparationQuotient.isInducing_mk,IsCountablyCompact.isCompact

theorem problem_13_4_2 [T35Space X] : Dense (PointwiseMaps X I) := by
  intro f
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨K,finite,ε,positive,sufficient⟩ := finiteSupport near
  letI := finite.fintype
  haveI : DiscreteTopology K := inferInstance
  let prescribed : C(K,ℝ) := ⟨fun x => (f x : ℝ),continuous_of_discreteTopology⟩
  obtain ⟨g,agrees⟩ := Chapter08.example_8_5_1 finite prescribed
  let extension : X → I := fun x => projIcc _ _ zero_le_one (g x)
  refine ⟨extension,sufficient _ ?_,continuous_projIcc.comp g.continuous⟩
  intro x member
  have equal : g x = (f x : ℝ) := congrFun agrees ⟨x,member⟩
  unfold extension
  rw [equal,projIcc_of_mem _ (f x).property,Subtype.coe_eta,dist_self]
  exact positive
abbrev ContinuousIntervalFunctionsPointDense := @problem_13_4_2 -- 317:35-37 | Interpolate finitely many prescribed values and project to the interval.

theorem problem_13_4_3_a (fine : ‹TopologicalSpace X› ≤ Chapter02.CocountableTopology X)
    (tight : CountableTightness X) : DiscreteTopology X := by
  apply discreteTopology_iff_forall_isOpen.mpr
  intro U
  apply isClosed_compl_iff.mp
  apply isClosed_of_closure_subset
  intro x adherent
  obtain ⟨B,inside,small,hit⟩ := tight _ _ adherent
  have closed : IsClosed B := isOpen_compl_iff.mp (fine _ fun _ => by simpa using small)
  exact inside (closed.closure_subset hit)
abbrev TightCocountableRefinementDiscrete := @problem_13_4_3_a -- 317:38-41 | Countable sets are closed in a cocountable refinement, so countable tightness forces discreteness.
theorem problem_13_4_3_b :
    ∃ t : TopologicalSpace ℝ, @T2Space ℝ t ∧ ¬ @CountableTightness ℝ t := by
  let usual := (inferInstance : TopologicalSpace ℝ)
  let t := usual ⊓ Chapter02.CocountableTopology ℝ
  have hausdorff : @T2Space ℝ t :=
    T2Space.of_injective_continuous Function.injective_id
      (continuous_id_of_le (show t ≤ usual from inf_le_left))
  refine ⟨t,hausdorff,fun tight => ?_⟩
  have discrete := @problem_13_4_3_a ℝ t inf_le_right tight
  have near : {0} ∈ @nhds ℝ t 0 := by rw [@nhds_discrete _ t discrete]; exact mem_pure.mpr rfl
  unfold t at near
  rw [nhds_inf] at near
  obtain ⟨U,nearU,V,nearV,inside⟩ := mem_inf_iff.mp near
  obtain ⟨W,subset,opened,member⟩ := mem_nhds_iff.mp nearV
  have small : U.Countable := ((opened ⟨0,member⟩).insert 0).mono fun x hit => by
    by_cases h : x ∈ W
    · exact Or.inl (inside ⟨hit,subset h⟩)
    · exact Or.inr h
  obtain ⟨r,positive,ball⟩ := Metric.mem_nhds_iff.mp nearU
  let scale (x : ℝ) : U := ⟨r * (Chapter04.LineToOpenInterval x).val,ball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos positive]
    exact mul_lt_of_lt_one_right positive (abs_lt.mpr (Chapter04.LineToOpenInterval x).property))⟩
  letI := small.to_subtype
  exact not_countable (Function.Injective.countable (f := scale) fun x y same =>
    Chapter04.LineToOpenInterval.injective (Subtype.ext
      (mul_left_cancel₀ positive.ne' (congrArg Subtype.val same))))
abbrev HausdorffSpaceWithoutCountableTightness := problem_13_4_3_b -- 317:38-41 | The join of Euclidean and cocountable opens is Hausdorff but has no countable tightness.

theorem problem_13_4_101 : ¬ Dense (PointwiseMaps I Bool) := by
  classical
  intro dense
  let step : I → Bool := fun x => decide (x = 1)
  have closed : IsClosed {g : I → Bool | g 0 = g 1} :=
    isClosed_eq (continuous_apply _) (continuous_apply _)
  have all : PointwiseMaps I Bool ⊆ {g | g 0 = g 1} :=
    fun _ regular => PreconnectedSpace.constant inferInstance regular
  have same : step 0 = step 1 := closure_minimal all closed (dense step)
  simp [step] at same
abbrev BinaryTargetFailsPointDensity := problem_13_4_101 -- 317:42-46 | Connectedness forces a closed endpoint equality that a binary step violates.

theorem problem_13_4_106 [CompactSpace X] [T2Space X] :
    IsCountablyCompact (PointwiseMaps X I) ↔ Finite X := by
  constructor
  · intro compact
    have all : ∀ f : X → I, Continuous f :=
      fun f => (p316_l45 Subset.rfl compact).closure_subset (problem_13_4_2 f)
    haveI : DiscreteTopology X := by
      classical
      apply discreteTopology_iff_forall_isOpen.mpr
      intro S
      have preimage := (isOpen_compl_singleton (x := (0 : I))).preimage
        (all (fun x => if x ∈ S then 1 else 0))
      convert preimage using 1
      ext x
      by_cases member : x ∈ S <;> simp [member]
    exact finite_of_compact_of_discrete
  · intro finite
    haveI : DiscreteTopology X := inferInstance
    have full : PointwiseMaps X I = univ :=
      eq_univ_iff_forall.mpr fun _ => continuous_of_discreteTopology
    rw [full]
    exact isCompact_univ.isCountablyCompact
abbrev IntervalPointSpaceCountablyCompactIffFinite := @problem_13_4_106 -- 318:25-27 | Density and closedness would make every interval-valued indicator continuous, forcing a finite compact source.

theorem problem_13_4_107 :
    ∃ h ∈ closure (PointwiseMaps I I), ¬ Continuous[weakBy (PointwiseMaps I I),_] h := by
  by_contra! regular
  have full : PointwiseMaps I I = univ := eq_univ_iff_forall.mpr fun h =>
    (regular h (problem_13_4_2 h)).comp (continuous_id_of_le (weakBy_le Subset.rfl))
  have finite := (problem_13_4_106 (X := I)).mp (by rw [full]; exact isCompact_univ.isCountablyCompact)
  haveI : Infinite I := PreconnectedSpace.infinite
  exact not_finite I
abbrev WeakSourceNeedsFamilyCompactness := problem_13_4_107 -- 318:28-29 | The full interval family has a pointwise closure member discontinuous even in the weak source topology.

end Wilansky.TopologyForAnalysis.Chapter13
