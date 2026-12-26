import Wilansky.TopologyForAnalysis.Chapter14.Punctures
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace Filter Chapter02 Chapter04 Chapter06 Chapter08
variable {X : Type*} [TopologicalSpace X]

theorem failsWithoutSeparation [ExtremallyDisconnected X] {u : ℕ → X} {x : X}
    (distinct : Function.Injective u) (miss : ∀ n, u n ≠ x) (limit : Tendsto u atTop (𝓝 x)) :
    (∃ v : ℕ → X, ∃ y, Function.Injective v ∧ (∀ n, v n ≠ y) ∧
      Tendsto v atTop (𝓝 y) ∧ ¬ SeparatedTerms v) ∧
    (∃ v : ℕ → X, ∃ y, Tendsto v atTop (𝓝 y) ∧ ¬ ∃ z, ∀ᶠ n in atTop, v n = z) := by
  refine ⟨⟨u,x,distinct,miss,limit,noDistinctLimit limit⟩,u,x,limit,?_⟩
  rintro ⟨z,eventual⟩
  obtain ⟨start,tail⟩ := eventually_atTop.mp eventual
  exact (Nat.ne_of_lt (Nat.lt_succ_self start)) (distinct
    ((tail start le_rfl).trans (tail _ (Nat.le_succ start)).symm))

theorem problem_14_1_2_t1 :
    let X := CofiniteTopology ℕ
    T1Space X ∧ ExtremallyDisconnected X ∧
    (∃ u : ℕ → X, ∃ x, Function.Injective u ∧ (∀ n, u n ≠ x) ∧
      Tendsto u atTop (𝓝 x) ∧ ¬ SeparatedTerms u) ∧
    (∃ u : ℕ → X, ∃ x, Tendsto u atTop (𝓝 x) ∧ ¬ ∃ z, ∀ᶠ n in atTop, u n = z) := by
  let e := @CofiniteTopology.of ℕ
  have injective := e.injective.comp Nat.succ_injective
  refine ⟨inferInstance,inferInstance,failsWithoutSeparation (x := e 0) injective
    (fun n equal => Nat.succ_ne_zero n (e.injective equal)) ?_⟩
  rw [CofiniteTopology.nhds_eq,← Nat.cofinite_eq_atTop]
  exact injective.tendsto_cofinite.mono_right le_sup_right
abbrev CofiniteSequenceCounterexamples := problem_14_1_2_t1 -- 323:15-18 | In a cofinite T1 space the two sequence conclusions both fail.

theorem problem_14_1_2_regular :
    letI : TopologicalSpace ℕ := ⊤
    RegularSpace ℕ ∧ ExtremallyDisconnected ℕ ∧
    (∃ u : ℕ → ℕ, ∃ x, Function.Injective u ∧ (∀ n, u n ≠ x) ∧
      Tendsto u atTop (𝓝 x) ∧ ¬ SeparatedTerms u) ∧
    (∃ u : ℕ → ℕ, ∃ x, Tendsto u atTop (𝓝 x) ∧ ¬ ∃ z, ∀ᶠ n in atTop, u n = z) := by
  letI : TopologicalSpace ℕ := ⊤
  exact ⟨inferInstance,inferInstance,failsWithoutSeparation Nat.succ_injective Nat.succ_ne_zero
    (by rw [nhds_top]; exact le_top)⟩
abbrev IndiscreteSequenceCounterexamples := problem_14_1_2_regular -- 323:15-18 | The same failures occur for indiscrete regular spaces.

theorem clopenSeparates {U A B : Set X} (both : IsClopen U) (inside : A ⊆ U)
    (away : B ⊆ Uᶜ) : CompletelySeparated A B := by
  classical
  refine ⟨⟨Uᶜ.indicator fun _ => 1,both.compl.continuous_indicator continuous_const⟩,
    fun x member => indicator_of_notMem (show x ∉ Uᶜ from not_not.mpr (inside member))
      (fun _ => (1 : ℝ)),
    fun x member => indicator_of_mem (away member) (fun _ => (1 : ℝ)),fun x => ?_⟩
  by_cases member : x ∈ Uᶜ <;> simp [member]

theorem problem_14_1_104_a [ExtremallyDisconnected X] : ZeroDimensional X ↔ RegularSpace X := by
  constructor
  · intro basis
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x U near
    obtain ⟨W,both,member,small⟩ := clopenLocalTest.mp basis x _ (mem_interior_iff_mem_nhds.mpr near)
      isOpen_interior
    exact ⟨W,both.2.mem_nhds member,both.1,small.trans interior_subset⟩
  intro regular
  apply clopenLocalTest.mpr
  intro x U member opened
  obtain ⟨F,near,closed,inside⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds member)
  exact ⟨_,⟨isClosed_closure,ExtremallyDisconnected.open_closure _ isOpen_interior⟩,
    subset_closure (mem_interior_iff_mem_nhds.mpr near),
    (closure_minimal interior_subset closed).trans inside⟩
abbrev RegularIffClopenBasis := @problem_14_1_104_a -- 323:28 | With open closures regularity and a clopen basis coincide.

theorem problem_14_1_104_b : ∃ t : TopologicalSpace (Beta ℕ),
    @ExtremallyDisconnected _ t ∧ @T2Space _ t ∧ ¬ @RegularSpace _ t ∧ ¬ @ZeroDimensional _ t := by
  obtain ⟨z,outside⟩ := betaNatOutside
  haveI := (example_14_1_1 (X := ℕ)).1
  have dense : Dense (AddedNaturalPoint z) := Dense.mono (subset_insert z _) (etaDense (X := ℕ))
  have failure := p111_l26 dense (fun opened =>
    problem_8_3_103_c outside opened.locallyCompactSpace)
  have property := problem_6_2_112 dense
  exact ⟨_,property,t2Space_antitone inf_le_left inferInstance,failure,
    fun basis => failure ((@problem_14_1_104_a (Beta ℕ)
      (SimpleExtension inferInstance (AddedNaturalPoint z)) property).mp basis)⟩
abbrev DenseRefinementNotRegular := problem_14_1_104_b -- 323:28-30 | Declaring a dense nonopen intermediate set open preserves Hausdorffness but destroys regularity.

def problem_14_1_113_def (X : Type*) [TopologicalSpace X] :=
  ∀ x y : X, x ≠ y → CompletelySeparated {x} {y}
abbrev CompletelyHausdorff := problem_14_1_113_def -- 323:56-57 | Distinct singletons can be completely separated.

theorem problem_14_1_114_a [ExtremallyDisconnected X] {U V : Set X}
    (first : IsOpen U) (second : IsOpen V) (apart : Disjoint U V) : CompletelySeparated U V :=
  clopenSeparates ⟨isClosed_closure,ExtremallyDisconnected.open_closure U first⟩
    subset_closure (fun _ member hit => disjoint_left.mp (apart.closure_left second) hit member)
abbrev DisjointOpensCompletelySeparated := @problem_14_1_114_a -- 323:60-61 | A clopen closure separates disjoint opens by a two-valued test.

theorem problem_14_1_113_a [T2Space X] (basis : ZeroDimensional X) : CompletelyHausdorff X := by
  intro x y different
  obtain ⟨U,both,member,inside⟩ := clopenLocalTest.mp basis x {y}ᶜ different isOpen_compl_singleton
  exact clopenSeparates both (singleton_subset_iff.mpr member)
    (singleton_subset_iff.mpr fun hit => inside hit rfl)
abbrev ClopenBasisSeparatesPoints := @problem_14_1_113_a -- 323:58-59 | A clopen base separates distinct Hausdorff points.
theorem problem_14_1_113_b [T2Space X] [ExtremallyDisconnected X] : CompletelyHausdorff X := by
  intro x y different
  obtain ⟨U,V,left,right,hx,hy,apart⟩ := t2_separation different
  exact clopenSeparates ⟨isClosed_closure,ExtremallyDisconnected.open_closure _ left⟩
    (singleton_subset_iff.mpr (subset_closure hx))
    (singleton_subset_iff.mpr fun hit => disjoint_left.mp (apart.closure_left right) hit hy)
abbrev OpenClosuresSeparatePoints := @problem_14_1_113_b -- 323:58-59 | Open closures suffice for complete Hausdorff separation.
theorem problem_14_1_114_b : ∃ t : TopologicalSpace (Beta ℕ), @ExtremallyDisconnected _ t ∧
    ∃ A B : Set (Beta ℕ), IsClosed[t] A ∧ IsClosed[t] B ∧ Disjoint A B ∧
      ¬ @CompletelySeparated _ t A B := by
  obtain ⟨t,property,hausdorff,failure,_⟩ := problem_14_1_104_b
  refine ⟨t,property,?_⟩
  letI : TopologicalSpace (Beta ℕ) := t
  by_contra! separates
  haveI := p081_l10.mpr (fun x F closed outside =>
    separates {x} F isClosed_singleton closed (disjoint_singleton_left.mpr outside))
  exact failure inferInstance
abbrev ClosedPairSeparationCanFail := problem_14_1_114_b -- 323:60-61 | Closed pairs need not be completely separated.

end Wilansky.TopologyForAnalysis.Chapter14
