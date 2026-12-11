import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Perfect
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_3
open Set Metric TopologicalSpace Filter
open scoped Topology
universe u

theorem singletonNowhereDense {α : Type u} [MetricSpace α] (x : α) :
    IsNowhereDense ({x} : Set α) ↔ ¬ IsOpen ({x} : Set α) := by
  rw [isClosed_singleton.isNowhereDense_iff]
  constructor
  · intro h ho
    rw [ho.interior_eq] at h
    exact singleton_nonempty x |>.ne_empty h
  · intro h
    by_contra hn
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
    have he : y = x := mem_singleton_iff.mp (interior_subset hy)
    subst y
    have hi : interior ({x} : Set α) = {x} := subset_antisymm interior_subset (singleton_subset_iff.mpr hy)
    exact h (hi ▸ isOpen_interior)
abbrev SingletonNowhereDense := @singletonNowhereDense

theorem finiteNowhereDense {α : Type u} [MetricSpace α]
    (hα : ∀ x : α, ¬ IsOpen ({x} : Set α)) (S : Set α) (hS : S.Finite) : IsNowhereDense S := by
  rw [hS.isClosed.isNowhereDense_iff]
  by_contra hn
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  have ho : IsOpen (interior S \ (S \ {x})) := isOpen_interior.sdiff (hS.sdiff.isClosed)
  have he : interior S \ (S \ {x}) = {x} := by
    ext y
    constructor
    · rintro ⟨hy,hyn⟩
      by_contra hyx
      exact hyn ⟨interior_subset hy,hyx⟩
    · rintro rfl
      exact ⟨hx,fun h => h.2 rfl⟩
  exact hα x (he ▸ ho)
abbrev FiniteNowhereDense := @finiteNowhereDense

theorem rationalIntervalDense :
    let R : Set (Icc (0 : ℝ) 1) := {x | ∃ q : ℚ, (q : ℝ) = x}
    R.Countable ∧ Dense R ∧ ¬ IsNowhereDense R := by
  dsimp only
  let R : Set (Icc (0 : ℝ) 1) := {x | ∃ q : ℚ, (q : ℝ) = x}
  have hc : R.Countable := (countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective
  have hd : Dense R := by
    have hd := (projIcc_surjective (a := (0 : ℝ)) (b := 1) (by norm_num)).denseRange.comp
      Rat.denseRange_cast continuous_projIcc
    apply hd.mono
    rintro x ⟨q,rfl⟩
    refine ⟨max 0 (min 1 q), ?_⟩
    simp only [Function.comp_apply, coe_projIcc, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]
  refine ⟨hc,hd,?_⟩
  intro hn
  have he := hn
  change interior (closure R) = ∅ at he
  rw [hd.closure_eq, interior_univ] at he
  exact univ_nonempty.ne_empty he
abbrev RationalIntervalDense := rationalIntervalDense

theorem convergentSequenceNowhereDense {α : Type u} [MetricSpace α] [CompleteSpace α]
    [PerfectSpace α] (s : ℕ → α) (x : α) (hs : Tendsto s atTop (nhds x)) :
    IsNowhereDense (range s) ∧ IsNowhereDense (insert x (range s)) := by
  have hc : (insert x (range s)).Countable := (countable_range s).insert x
  have hclosed : IsClosed (insert x (range s)) := hs.isCompact_insert_range.isClosed
  have hm : IsMeagre (insert x (range s)) := by
    apply isMeagre_iff_countable_union_isNowhereDense.mpr
    refine ⟨(fun y => ({y} : Set α)) '' insert x (range s), ?_, hc.image _, ?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact (singletonNowhereDense y).mpr (not_isOpen_singleton y)
    · intro y hy
      exact mem_sUnion.mpr ⟨{y},⟨y,hy,rfl⟩,rfl⟩
  have hn : IsNowhereDense (insert x (range s)) := by
    rw [hclosed.isNowhereDense_iff]
    apply not_nonempty_iff_eq_empty.mp
    intro hne
    exact not_isMeagre_of_isOpen isOpen_interior hne (hm.mono interior_subset)
  exact ⟨hn.mono (subset_insert x _),hn⟩
abbrev ConvergentSequenceNowhereDense := @convergentSequenceNowhereDense
end Kaplansky.SetTheoryAndMetricSpaces.Section6_3


