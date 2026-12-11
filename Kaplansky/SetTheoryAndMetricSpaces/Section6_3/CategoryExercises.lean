import Kaplansky.SetTheoryAndMetricSpaces.Section6_3.CategoryBasics
import Kaplansky.SetTheoryAndMetricSpaces.Section6_3.CategoryExamples
import Mathlib.Topology.Instances.Irrational

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_3
open Set TopologicalSpace
universe u v

theorem exercise_1 {α : Type u} [MetricSpace α] (S : Set (Set α)) (hS : S.Finite)
    (hs : ∀ A ∈ S, IsNowhereDense A) : IsNowhereDense (⋃₀ S) := by
  induction S,hS using Set.Finite.induction_on with
  | empty => simp
  | @insert A S hS hnot ih =>
    have hA := hs A (mem_insert A S)
    have hB := ih (fun B hB => hs B (mem_insert_of_mem A hB))
    rw [sUnion_insert,IsNowhereDense,closure_union,interior_eq_empty_iff_dense_compl,compl_union]
    exact (interior_eq_empty_iff_dense_compl.mp hA).inter_of_isOpen_left
      (interior_eq_empty_iff_dense_compl.mp hB) isClosed_closure.isOpen_compl
abbrev FiniteUnionNowhereDense := @exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] (A B : Set α) (h : A ⊆ B) :
    (IsMeagre B → IsMeagre A) ∧ (¬ IsMeagre A → ¬ IsMeagre B) :=
  ⟨fun hB => hB.mono h,fun hA hB => hA (hB.mono h)⟩
abbrev CategoryMonotonicity := @exercise_2

theorem exercise_3 {α : Type u} [MetricSpace α] (A : Set α) (hA : IsNowhereDense A)
    (x : α) (hx : x ∈ A) : ¬ IsOpen ({x} : Set α) :=
  (singletonNowhereDense x).mp (hA.mono (singleton_subset_iff.mpr hx))
abbrev NowhereDenseNoIsolatedPoints := @exercise_3

theorem exercise_4 (α : Type u) [MetricSpace α] [Countable α] :
    IsMeagre (univ : Set α) ↔ ∀ x : α, ¬ IsOpen ({x} : Set α) := by
  constructor
  · intro h x hx
    obtain ⟨S,hs,hc,hcover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp (hcover (mem_univ x))
    exact exercise_3 A (hs A hA) x hxA hx
  · intro h
    have hm : IsMeagre (⋃ x : α, ({x} : Set α)) :=
      isMeagre_iUnion (fun x => ((singletonNowhereDense x).mpr (h x)).isMeagre)
    simpa only [iUnion_of_singleton α] using hm
abbrev CountableMeagreIffNoIsolatedPoints := exercise_4

theorem exercise_5 (α : Type u) [MetricSpace α] [CompleteSpace α] [Countable α] [Infinite α] :
    Set.Infinite {x : α | IsOpen ({x} : Set α)} := by
  intro hfin
  have hd : Dense (⋃ x : α, interior ({x} : Set α)) :=
    dense_iUnion_interior_of_closed (fun _ => isClosed_singleton) (iUnion_of_singleton α)
  have hs : (⋃ x : α, interior ({x} : Set α)) ⊆ {x | IsOpen ({x} : Set α)} := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    have hxy : x = y := mem_singleton_iff.mp (interior_subset hy)
    subst y
    have he : interior ({x} : Set α) = {x} := subset_antisymm interior_subset (singleton_subset_iff.mpr hy)
    change IsOpen ({x} : Set α)
    exact he ▸ isOpen_interior
  have he := (hd.mono hs).closure_eq
  rw [hfin.isClosed.closure_eq] at he
  exact Set.infinite_univ (he ▸ hfin)
abbrev CountableCompleteInfinitelyManyIsolatedPoints := exercise_5

theorem exercise_6 {α : Type u} [MetricSpace α] [CompleteSpace α]
    {ι : Type v} [Countable ι] (U : ι → Set α) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i, Dense (U i)) : Dense (⋂ i, U i) := dense_iInter_of_isOpen ho hd
abbrev CountableDenseOpenIntersection := @exercise_6

theorem exercise_7 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (A : Set α) (B : Set β) (hA : IsNowhereDense A) (_hB : IsNowhereDense B) :
    IsNowhereDense (A ×ˢ B) := by
  rw [IsNowhereDense,closure_prod_eq,interior_prod_eq,hA,empty_prod]
abbrev ProductNowhereDense := @exercise_7

theorem exercise_8 (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β]
    (hα : IsMeagre (univ : Set α)) (_hβ : IsMeagre (univ : Set β)) :
    IsMeagre (univ : Set (α × β)) := by
  obtain ⟨S,hs,hc,hcover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hα
  apply isMeagre_iff_countable_union_isNowhereDense.mpr
  refine ⟨(fun A => A ×ˢ (univ : Set β)) '' S,?_,hc.image _,?_⟩
  · rintro _ ⟨A,hA,rfl⟩
    rw [IsNowhereDense,closure_prod_eq,interior_prod_eq,hs A hA,empty_prod]
  · rintro ⟨x,y⟩ _
    obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp (hcover (mem_univ x))
    exact mem_sUnion.mpr ⟨A ×ˢ univ,⟨A,hA,rfl⟩,hxA,mem_univ y⟩
abbrev ProductFirstCategory := exercise_8

theorem exercise_9 : ¬ ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧
    {x : ℝ | Irrational x} = ⋃ n, F n := by
  rintro ⟨F,hF,he⟩
  have hI : interior {x : ℝ | Irrational x} = ∅ := Rat.denseRange_cast.interior_compl
  have hn (n : ℕ) : IsNowhereDense (F n) := by
    rw [(hF n).isNowhereDense_iff]
    apply eq_empty_of_subset_empty
    rw [← hI]
    apply interior_mono
    rw [he]
    exact subset_iUnion F n
  exact not_isMeagre_of_isGδ_of_dense IsGδ.setOf_irrational dense_irrational
    (he ▸ isMeagre_iUnion (fun n => (hn n).isMeagre))
abbrev IrrationalsNotCountableUnionClosed := exercise_9
end Kaplansky.SetTheoryAndMetricSpaces.Section6_3
