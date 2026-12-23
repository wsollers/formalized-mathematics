import Tao.Analysis2.Chapter02.SmallComplements

/-! Exercises 2.5.8–9, 2.5.15. Sequences and countability (PDF 51–52). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

variable {X : Type*}

section Topology

variable [TopologicalSpace X]

def exercise_2_5_8_countable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ V : ℕ → Set X, (∀ n, OpenNeighborhood x (V n)) ∧
    ∀ U, OpenNeighborhood x U → ∃ n, V n ⊆ U
abbrev CountableLocalBases := exercise_2_5_8_countable

theorem exercise_2_5_8 (hc : CompactTopology X) (hb : CountableLocalBases X) (u : ℕ → X) :
    ∃ v x, Subsequence v u ∧ TopologicalLimit 0 v x := by
  have hex : ∃ x, ∀ V, OpenNeighborhood x V → ∀ N : ℕ, ∃ n ≥ N, u n ∈ V := by
    by_contra! hn
    choose V hV N hN using hn
    have ho := fun x => (hV x).1
    have hcover : univ ⊆ ⋃ x, V x := fun x _ => mem_iUnion.mpr ⟨x, (hV x).2⟩
    obtain ⟨F,hF⟩ := hc V ho hcover
    obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (hF (mem_univ (u (F.sup N))))
    exact hN x _ (Finset.le_sup (f := N) hx) hm
  obtain ⟨x,hx⟩ := hex
  obtain ⟨V,hV,hbasis⟩ := hb x
  let W := fun k => ⋂ i ∈ Finset.range (k + 1), V i
  have hw : ∀ k, OpenNeighborhood x (W k) := fun k =>
    ⟨isOpen_biInter_finset (fun i _ => (hV i).1), mem_iInter₂.mpr (fun i _ => (hV i).2)⟩
  have hh : ∀ k, ∃ᶠ n in atTop, u n ∈ W k :=
    fun k => frequently_atTop.mpr (hx _ (hw k))
  obtain ⟨φ, hφ, hp⟩ := extraction_forall_of_frequently hh
  refine ⟨u ∘ φ, x, ⟨φ,hφ,fun _ => rfl⟩, fun U hu => ?_⟩
  obtain ⟨i,hi⟩ := hbasis U hu
  exact ⟨i, by omega, fun n hn => hi (mem_iInter₂.mp (hp n) i (Finset.mem_range.mpr (by omega)))⟩

abbrev CompactFirstCountableSubsequence := @exercise_2_5_8

theorem exercise_2_5_9 (E : Set X) (x : X) :
    (x ∈ TopologicalClosure E ↔ x ∈ TopologicalInterior E ∨ x ∈ TopologicalBoundary E) ∧
    ((∃ u : ℕ → X, (∀ n ≥ 1, u n ∈ E) ∧ TopologicalLimit 1 u x) → x ∈ TopologicalClosure E) := by
  constructor
  · rw [topClosure_eq, topInterior_eq, topBoundary_eq, frontier]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩,
      fun h => h.elim (fun hx => subset_closure (interior_subset hx)) (fun hx => hx.1)⟩
  · rintro ⟨u,hu,hl⟩ V hv
    obtain ⟨N,hm,hN⟩ := hl V hv
    exact ⟨u N, hN N le_rfl, hu N (by omega)⟩

abbrev TopologicalAdherenceTest := @exercise_2_5_9
abbrev p049_l38 := @exercise_2_5_9
abbrev ClosureFromSequence := @p049_l38

end Topology

theorem cocountableLimit (u : ℕ → X) (x : X) :
    @TopologicalLimit X (countableComplement X) 1 u x ↔ ∃ N, ∀ n ≥ N, u n = x := by
  constructor
  · intro h
    let V := (range u \ {x})ᶜ
    have ho : @OpenNeighborhood X (countableComplement X) x V := by
      refine ⟨?_, by simp [V]⟩
      change V = ∅ ∨ Vᶜ.Countable
      right
      rw [show Vᶜ = range u \ {x} by simp [V]]
      exact (countable_range u).mono sdiff_subset
    obtain ⟨N,_,hN⟩ := h V ho
    exact ⟨N, fun n hn => by_contra fun hne => hN n hn ⟨mem_range_self n,hne⟩⟩
  · rintro ⟨N,hN⟩ V hv
    exact ⟨max N 1, by omega, fun n hn => (hN n (by omega)).symm ▸ hv.2⟩

variable [Uncountable X]

theorem noCocountableSingleton (x : X) : ¬ @IsOpen X (countableComplement X) {x} := by
  intro h
  change ({x} : Set X) = ∅ ∨ ({x} : Set X)ᶜ.Countable at h
  have hc := h.resolve_left (singleton_nonempty x).ne_empty
  apply not_countable_univ (α := X)
  exact (hc.insert x).mono (fun y _ => (eq_or_ne y x).elim Or.inl (fun hn => Or.inr hn))

theorem exercise_2_5_9_counterexample (x : X) :
    letI := countableComplement X
    let E : Set X := {x}ᶜ
    x ∈ TopologicalClosure E ∧ (x ∈ TopologicalInterior E ∨ x ∈ TopologicalBoundary E) ∧
      ¬ ∃ u : ℕ → X, (∀ n ≥ 1, u n ∈ E) ∧ TopologicalLimit 1 u x := by
  letI := countableComplement X
  let E : Set X := {x}ᶜ
  have hx : x ∈ TopologicalClosure E := by
    intro V hv
    by_contra he
    have heq : V = {x} := by
      apply Subset.antisymm
      · exact fun y hy => by_contra fun hn => he ⟨y,hy,hn⟩
      · exact singleton_subset_iff.mpr hv.2
    exact noCocountableSingleton x (heq ▸ hv.1)
  refine ⟨hx, (exercise_2_5_9 E x).1.mp hx, ?_⟩
  rintro ⟨u,hu,hl⟩
  obtain ⟨N,hN⟩ := (cocountableLimit _ _).mp hl
  exact hu (max N 1) (le_max_right ..) (hN _ (le_max_left ..))

abbrev AdherentWithoutSequence := @exercise_2_5_9_counterexample

theorem exercise_2_5_15_counterexample (x : X) :
    (∀ y : X, ∀ u : ℕ → X, @TopologicalLimit X (countableComplement X) 1 u y →
      @TopologicalLimit X ⊥ 1 (id ∘ u) (id y)) ∧
    ¬ @TopologicallyContinuousAt X X (countableComplement X) ⊥ id x ∧
    ¬ @TopologicallyContinuous X X (countableComplement X) ⊥ id := by
  have hn : ¬ @TopologicallyContinuousAt X X (countableComplement X) ⊥ id x := by
    intro h
    obtain ⟨U,hu,hs⟩ := h {x} ⟨trivial, rfl⟩
    have he : U = {x} := Subset.antisymm (fun t ht => hs ⟨t,ht,rfl⟩)
      (singleton_subset_iff.mpr hu.2)
    exact noCocountableSingleton x (he ▸ hu.1)
  refine ⟨?_, hn, fun h => hn (h x)⟩
  intro y u h V hv
  obtain ⟨N,hN⟩ := (cocountableLimit _ _).mp h
  exact ⟨max N 1, by omega, fun n hn => by
    rw [Function.comp_apply, hN n (by omega)]
    exact hv.2⟩

abbrev SequentiallyContinuousDiscontinuous := @exercise_2_5_15_counterexample

end

end Tao.Analysis2.Chapter02
