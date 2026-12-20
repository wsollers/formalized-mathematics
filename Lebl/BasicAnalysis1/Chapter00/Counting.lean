import Lebl.BasicAnalysis1.Chapter00.Sets
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.PNat.Equiv
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.Interval.Set.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! §0.3.5. All cardinal comparisons are in a common universe. In statements
comparing directly to the type `ℕ+` we use small types. -/

namespace Lebl.BasicAnalysis1.Chapter00

noncomputable section

open Cardinal Function Set

universe u

theorem definition_0_3_26 (A B : Type u) : #A = #B ↔ ∃ f : A → B, Bijective f := by
  rw [Cardinal.eq]
  exact ⟨fun ⟨e⟩ => ⟨e, e.bijective⟩, fun ⟨f, hf⟩ => ⟨Equiv.ofBijective f hf⟩⟩

abbrev SameCardinalityByBijection := definition_0_3_26

theorem p017_l28 {α : Type*} (v : Fin 3 → α) (hv : Injective v) :
    ∃ f g : Fin 3 ≃ range v, (∀ i, (f i).val = v i) ∧ f ≠ g := by
  let f := Equiv.ofInjective v hv
  refine ⟨f, (Equiv.swap 0 1).trans f, fun _ => rfl, ?_⟩
  intro he
  have h : f 0 = f (Equiv.swap 0 1 0) := congrArg (fun e : Fin 3 ≃ range v => e 0) he
  have := f.injective h
  simp at this

abbrev TwoBijectionsOntoThreeLabels := @p017_l28

theorem p017_l30 : Equivalence (fun A B : Type u => Nonempty (A ≃ B)) :=
  ⟨fun A => ⟨Equiv.refl A⟩, fun {_ _} ⟨e⟩ => ⟨e.symm⟩,
    fun {_ _ _} ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev EquinumerosityIsAnEquivalence := p017_l30

theorem p017_l33 {α : Type*} (A : Set α) :
    (#A = #(∅ : Set α) ↔ A = ∅) ∧ (A.Nonempty → ¬Nonempty (A → ↥(∅ : Set α))) := by
  rw [mk_emptyCollection, mk_set_eq_zero_iff]
  exact ⟨Iff.rfl, fun ⟨x, hx⟩ ⟨f⟩ => (f ⟨x, hx⟩).property⟩

abbrev EmptyCardinalAndNoMap := @p017_l33

def oneBased (n : ℕ) : Fin n ≃ ↥(Icc (1 : ℕ) n) where
  toFun i := ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
  invFun j := ⟨j.val - 1, by have := j.2.1; have := j.2.2; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.2.1)

theorem definition_0_3_27 (A : Type u) :
    (∀ n : ℕ, #A = n ↔ Nonempty (A ≃ ↥(Icc (1 : ℕ) n))) ∧
    (#A = 0 ↔ IsEmpty A) ∧
    (Finite A ↔ IsEmpty A ∨ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃ ↥(Icc (1 : ℕ) n))) ∧
    (Infinite A ↔ ¬Finite A) := by
  have size (n : ℕ) : #A = n ↔ Nonempty (A ≃ ↥(Icc (1 : ℕ) n)) :=
    mk_eq_nat_iff.trans ⟨fun ⟨e⟩ => ⟨e.trans (oneBased n)⟩,
      fun ⟨e⟩ => ⟨e.trans (oneBased n).symm⟩⟩
  refine ⟨size, mk_eq_zero_iff, ?_, not_finite_iff_infinite.symm⟩
  constructor
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp h
    cases n with
    | zero => exact Or.inl ⟨fun a => Fin.elim0 (e a)⟩
    | succ n => exact Or.inr ⟨n + 1, Nat.succ_pos _, ⟨e.trans (oneBased _)⟩⟩
  · rintro (h | ⟨n, _, ⟨e⟩⟩)
    · letI := h
      infer_instance
    · exact finite_iff_exists_equiv_fin.mpr ⟨n, ⟨e.trans (oneBased n).symm⟩⟩

abbrev FiniteSizeByInitialSegments := definition_0_3_27

theorem exercise_0_3_5_hint {m n : ℕ} (h : m < n) :
    ¬Nonempty (↥(Icc (1 : ℕ) n) ↪ ↥(Icc (1 : ℕ) m)) := by
  rintro ⟨f⟩
  let g := ((oneBased n).toEmbedding.trans f).trans (oneBased m).symm.toEmbedding
  exact h.not_ge (by simpa using Fintype.card_le_of_injective g g.injective)

abbrev NoInjectionDownward := @exercise_0_3_5_hint

theorem exercise_0_3_5 (A : Type u) [Finite A] [Nonempty A] :
    ∃! n : ℕ, 1 ≤ n ∧ Nonempty (A ≃ ↥(Icc (1 : ℕ) n)) := by
  letI := Fintype.ofFinite A
  let e := (Fintype.equivFin A).trans (oneBased _)
  refine ⟨Fintype.card A, ⟨Fintype.card_pos, ⟨e⟩⟩, ?_⟩
  rintro m ⟨_, ⟨g⟩⟩
  exact le_antisymm
    (le_of_not_gt fun h => exercise_0_3_5_hint h ⟨(g.symm.trans e).toEmbedding⟩)
    (le_of_not_gt fun h => exercise_0_3_5_hint h ⟨(e.symm.trans g).toEmbedding⟩)

abbrev UniquePositiveFiniteSize := exercise_0_3_5

theorem exercise_0_3_21 {α : Type*} {A B : Set α} (h : A ⊆ B) (hb : B.Finite) :
    A.Finite ∧ (A.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃ ↥(Icc (1 : ℕ) n))) := by
  have ha := hb.subset h
  refine ⟨ha, fun hne => ?_⟩
  letI := ha.fintype
  letI : Nonempty A := hne.to_subtype
  exact ⟨Fintype.card A, Fintype.card_pos, ⟨(Fintype.equivFin A).trans (oneBased _)⟩⟩

abbrev EnumerateFiniteSubset := @exercise_0_3_21

theorem definition_0_3_28 (A B : Type u) :
    (#A ≤ #B ↔ Nonempty (A ↪ B)) ∧
    (#A < #B ↔ Nonempty (A ↪ B) ∧ ¬Nonempty (A ≃ B)) := by
  exact ⟨Cardinal.le_def A B, by rw [lt_iff_le_and_ne, Cardinal.le_def, ne_eq, Cardinal.eq]⟩

abbrev CompareByInjections := definition_0_3_28

theorem p018_l07 (A B : Type u) :
    (Nonempty (A ≃ B) ↔ Nonempty (A ↪ B) ∧ Nonempty (B ↪ A)) ∧
    (Nonempty (A ↪ B) ∨ Nonempty (B ↪ A)) := by
  simp only [← Cardinal.eq, ← Cardinal.le_def]
  exact ⟨le_antisymm_iff, le_total _ _⟩

abbrev MutualEmbeddingsAndComparability := p018_l07

theorem definition_0_3_29 (A : Type) :
    (#A = ℵ₀ ↔ Nonempty (A ≃ ℕ+)) ∧
    (Countable A ↔ Finite A ∨ Nonempty (A ≃ ℕ+)) ∧
    (Uncountable A ↔ ¬ Countable A) := by
  have h : #A = ℵ₀ ↔ Nonempty (A ≃ ℕ+) := by rw [← Cardinal.eq, mk_pnat]
  refine ⟨h, ?_, ?_⟩
  · rw [← h, ← mk_le_aleph0_iff, ← mk_lt_aleph0_iff, le_iff_lt_or_eq]
  · exact uncountable_iff_not_countable A

abbrev CountabilityAlternatives := definition_0_3_29

theorem p018_l16 : #ℕ+ = ℵ₀ := Cardinal.mk_pnat

abbrev AlephZeroPositiveNaturals := p018_l16

def example_0_3_30 : ℕ+ ≃ ↥example_0_3_3_iv :=
  Equiv.ofInjective (fun n : ℕ+ => 2 * n) (fun _ _ h => mul_left_cancel h)

abbrev DoublingBijection := example_0_3_30

theorem exercise_0_3_24_a {α : Type} {A B : Set α} (h : A ⊆ B) (e : B ≃ ℕ+) :
    A.Countable ∧ ((∃ n : ℕ, Nonempty (A ≃ ↥(Icc (1 : ℕ) n))) ∨ Nonempty (A ≃ ℕ+)) := by
  let f : A → ℕ+ := fun a => e ⟨a.val, h a.2⟩
  have hf : Injective f := fun _ _ he => by
    have eq := congrArg Subtype.val (e.injective he)
    exact Subtype.ext eq
  constructor
  · apply le_aleph0_iff_set_countable.mp
    exact (mk_le_of_injective hf).trans_eq mk_pnat
  · rcases finite_or_infinite A with ha | ha
    · obtain ⟨n, ⟨g⟩⟩ := finite_iff_exists_equiv_fin.mp ha
      exact Or.inl ⟨n, ⟨g.trans (oneBased n)⟩⟩
    · letI : Infinite A := ha
      exact Or.inr (Embedding.antisymm ⟨f, hf⟩
        (Equiv.pnatEquivNat.toEmbedding.trans (Infinite.natEmbedding A)))

abbrev EnumerateSubsetOfDenumerableSet := @exercise_0_3_24_a

theorem exercise_0_3_24_b (A : Type) (h : #A < #ℕ+) : Finite A := by
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h.le
  have hc := (exercise_0_3_24_a (subset_univ (range f)) (Equiv.Set.univ ℕ+)).1
  have hc' : Countable A :=
    mk_le_aleph0_iff.mp ((mk_range_eq f f.injective).symm.trans_le
      (le_aleph0_iff_set_countable.mpr hc))
  rcases (definition_0_3_29 A).2.1.mp hc' with ha | he
  · exact ha
  · exact (h.ne (mk_congr he.some)).elim

abbrev BelowAlephZeroIsFinite := exercise_0_3_24_b

theorem p018_l33 {α : Type*} {A B : Set α} (h : A ⊆ B) :
    (B.Countable → A.Countable) ∧ (¬A.Countable → ¬B.Countable) ∧ (B.Finite → A.Finite) :=
  ⟨fun hb => hb.mono h, fun ha hb => ha (hb.mono h), fun hb => hb.subset h⟩

abbrev HereditarySizeBounds := @p018_l33

theorem exercise_0_3_25 (S : Type) (h : #ℕ+ ≤ #S) :
    ∃ A : Set S, Nonempty (A ≃ ℕ+) ∧ Nonempty (↥(Aᶜ : Set S) ≃ S) := by
  obtain ⟨e⟩ := (Cardinal.le_def ℕ S).mp ((mk_nat.trans mk_pnat.symm).trans_le h)
  let f := fun n : ℕ => e (2 * n)
  have hf : Injective f := by
    intro m n he
    have hmn : 2 * m = 2 * n := e.injective he
    omega
  let A := range f
  have ha : #A = ℵ₀ := (mk_range_eq f hf).trans mk_nat
  have odd (n : ℕ) : e (2*n+1) ∈ Aᶜ := by
    rintro ⟨k, hk⟩
    have : 2 * k = 2 * n + 1 := e.injective hk
    omega
  let g : ℕ → ↥(Aᶜ : Set S) := fun n => ⟨e (2*n+1), odd n⟩
  have hg : Injective g := by
    intro m n he
    have : 2 * m + 1 = 2 * n + 1 := e.injective (congrArg Subtype.val he)
    omega
  have hlarge : ℵ₀ ≤ #(Aᶜ : Set S) := mk_nat.symm.trans_le (mk_le_of_injective hg)
  refine ⟨A, Cardinal.eq.mp (ha.trans mk_pnat.symm), Cardinal.eq.mp ?_⟩
  exact (Cardinal.add_eq_right hlarge (ha.trans_le hlarge)).symm.trans (mk_sum_compl A)

abbrev RemoveCountablyManyWithoutChangingSize := exercise_0_3_25

theorem p018_l21 (A : Type) :
    Infinite A ↔ ∃ S : Set A, S ⊂ univ ∧ Nonempty (A ≃ S) := by
  constructor
  · intro h
    obtain ⟨S, ⟨f⟩, ⟨g⟩⟩ := exercise_0_3_25 A (mk_pnat.trans_le (Cardinal.infinite_iff.mp h))
    exact ⟨Sᶜ, (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨(f.symm 1).val, mem_univ _, fun hn => hn (f.symm 1).2⟩, ⟨g.symm⟩⟩
  · rintro ⟨S, hS, ⟨e⟩⟩
    apply not_finite_iff_infinite.mp
    intro hfin
    letI := hfin
    have hi : Injective (fun a => (e a).val) := Subtype.val_injective.comp e.injective
    obtain ⟨x, _, hx⟩ := (ssubset_iff_of_subset (subset_univ _)).mp hS
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi x
    exact hx (ha ▸ (e a).2)

abbrev InfiniteExactlyWhenEquinumerousWithProperPart := p018_l21

end

end Lebl.BasicAnalysis1.Chapter00
