import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedSets
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.NatEmbedding

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology
universe u

theorem exercise_14 {α : Type u} [MetricSpace α] :
    (∀ U : Set α, IsOpen U → ∃ F : ℕ → Set α, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n) ∧
    (∀ F : Set α, IsClosed F → ∃ U : ℕ → Set α, (∀ n, IsOpen (U n)) ∧ F = ⋂ n, U n) := by
  constructor
  · intro U hU
    obtain ⟨F, hF, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
    refine ⟨fun n => (F n)ᶜ, fun n => (hF n).isClosed_compl, ?_⟩
    simpa using congrArg compl he
  · intro F hF
    exact hF.isGδ.eq_iInter_nat
abbrev CountableClosedOpenRepresentations := @exercise_14

theorem exercise_15 (α : Type u) [MetricSpace α] [Infinite α] :
    ∃ S : Set α, S.Infinite ∧ DiscreteTopology S := exists_infinite_discreteTopology α
abbrev InfiniteDiscreteSubspace := @exercise_15

theorem exercise_16 (α : Type u) [MetricSpace α] :
    DiscreteTopology α ↔ ∀ s : ℕ → α, ∀ x, Tendsto s atTop (nhds x) → ∀ᶠ n in atTop, s n = x := by
  constructor
  · intro hd s x ht
    exact ht.eventually ((isOpen_discrete ({x} : Set α)).mem_nhds rfl)
  · intro h
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    apply isClosed_compl_iff.mp
    apply isSeqClosed_iff_isClosed.mp
    intro s y hs ht
    obtain ⟨n, hn⟩ := (h s y ht).exists
    simpa only [hn] using hs n
abbrev DiscreteIffEventuallyConstantSequences := @exercise_16

theorem exercise_17 (α : Type u) [MetricSpace α] :
    DiscreteTopology α ↔ ∀ S : Set α, ∀ x, ¬AccPt x (𝓟 S) := by
  constructor
  · intro hd S x ha
    obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.mp ha {x} ((isOpen_discrete ({x} : Set α)).mem_nhds rfl)
    exact hne hy.1
  · intro h
    apply discreteTopology_iff_nhds_ne.mpr
    intro x
    by_contra hn
    apply h univ x
    rw [accPt_principal_iff_nhdsWithin]
    simpa only [Set.sdiff_eq, univ_inter] using (show (nhdsWithin x {x}ᶜ).NeBot from ⟨hn⟩)
abbrev DiscreteIffNoLimitPoints := @exercise_17

theorem exercise_18 {α : Type u} [MetricSpace α] {s : ℕ → α} {x : α}
    (hs : Function.Injective s) (ht : Tendsto s atTop (nhds x))
    (f : range s → range s) (hf : Function.Injective f) :
    Tendsto (fun n => (f ⟨s n, mem_range_self n⟩ : α)) atTop (nhds x) := by
  let e : ℕ ≃ range s := Equiv.ofInjective s hs
  let g : ℕ → ℕ := fun n => e.symm (f (e n))
  have hg : Function.Injective g := e.symm.injective.comp (hf.comp e.injective)
  have hgt : Tendsto g atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hg.tendsto_cofinite
  have heq : (fun n => (f ⟨s n, mem_range_self n⟩ : α)) = s ∘ g := by
    funext n
    exact (congrArg Subtype.val (e.apply_symm_apply (f (e n)))).symm
  rw [heq]
  exact ht.comp hgt
abbrev InjectiveReorderingPreservesLimit := @exercise_18

theorem exercise_19 (α : Type u) [MetricSpace α] (h : ({U : Set α | IsOpen U} : Set (Set α)).Countable) :
    _root_.Countable α := by
  letI : _root_.Countable {U : Set α // IsOpen U} := h.to_subtype
  let f : α → {U : Set α // IsOpen U} := fun x => ⟨{x}ᶜ, isOpen_compl_singleton⟩
  apply Function.Injective.countable (f := f)
  intro x y he
  have hh : ({x} : Set α)ᶜ = {y}ᶜ := congrArg Subtype.val he
  exact singleton_injective (compl_injective hh)
abbrev CountablyManyOpenSets := @exercise_19

theorem exercise_20 {α : Type u} [MetricSpace α] {A B : Set α}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  normal_separation hA hB hd
abbrev SeparateDisjointClosedSets := @exercise_20

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
