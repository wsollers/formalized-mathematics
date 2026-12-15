import Bartle.RealAnalysis.Chapter01.Sets
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set

/-! §1.3. An index `i : Fin n` labels element `i.val + 1`. -/

namespace Bartle.RealAnalysis.Chapter01

open Set
variable {α β : Type*} {m n : ℕ} {A B C S T : Set α}

def p028_l46 (n : ℕ) : Fin n ≃ Icc (1 : ℕ) n where
  toFun i := ⟨i.val+1, by omega, by omega⟩
  invFun i := ⟨i.val-1,by have h := i.property; simp only [mem_Icc] at h; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv i := Subtype.ext (Nat.sub_add_cancel i.property.1)

def definition_1_3_1_b (X : Type*) (n : ℕ) := Nonempty (Fin n ≃ X)

theorem p028_l60 (S : Set α) (n : ℕ) :
    definition_1_3_1_b S n ↔ S.Finite ∧ S.ncard = n := by
  constructor
  · rintro ⟨e⟩
    letI := Fintype.ofEquiv (Fin n) e
    exact ⟨Set.toFinite _,(fintypeCard_eq_ncard S).symm.trans
      ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))⟩
  · rintro ⟨h,hn⟩
    letI := h.fintype
    exact ⟨(Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard S).trans hn)).symm⟩

theorem definition_1_3_1_a (α : Type*) : definition_1_3_1_b (∅ : Set α) 0 :=
  ⟨Equiv.equivOfIsEmpty _ _⟩

theorem definition_1_3_1_c (X : Type*) :
    Finite X ↔ IsEmpty X ∨ ∃ n : ℕ, 1 ≤ n ∧ definition_1_3_1_b X n := by
  constructor
  · intro h
    obtain ⟨n,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp h
    cases n with
    | zero => exact Or.inl ⟨fun x => Fin.elim0 (e x)⟩
    | succ k => exact Or.inr ⟨k+1,by omega,⟨e.symm⟩⟩
  · rintro (h | ⟨n,_,⟨e⟩⟩)
    · letI := h
      infer_instance
    · exact e.finite_iff.mp inferInstance

theorem definition_1_3_1_d (X : Type*) : Infinite X ↔ ¬Finite X := not_finite_iff_infinite.symm

theorem p028_l67 (X : Type*) (n : ℕ) :
    definition_1_3_1_b X n ↔ Nonempty (X ≃ Fin n) :=
  ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

theorem p028_l68 (e : α ≃ β) : definition_1_3_1_b α n ↔ definition_1_3_1_b β n :=
  ⟨fun ⟨f⟩ => ⟨f.trans e⟩,fun ⟨g⟩ => ⟨g.trans e.symm⟩⟩

theorem p029_l03 (e : α ≃ β) : Finite α ↔ Finite β := e.finite_iff

theorem p029_l03_exists (X : Type*) (n : ℕ) :
    (definition_1_3_1_b X n ↔ ∃ Y : Type, definition_1_3_1_b Y n ∧ Nonempty (X ≃ Y)) ∧
    (Finite X ↔ ∃ Y : Type, Finite Y ∧ Nonempty (X ≃ Y)) := by
  constructor
  · constructor
    · rintro ⟨e⟩
      exact ⟨Fin n,⟨Equiv.refl _⟩,⟨e.symm⟩⟩
    · rintro ⟨Y,h,⟨e⟩⟩
      exact (p028_l68 e).mpr h
  · constructor
    · intro h
      obtain ⟨k,e⟩ := finite_iff_exists_equiv_fin.mp h
      exact ⟨Fin k,inferInstance,e⟩
    · rintro ⟨Y,h,⟨e⟩⟩
      exact (p029_l03 e).mpr h

theorem theorem_1_3_2_corrected (h : Finite α) : ∃! n, definition_1_3_1_b α n := by
  obtain ⟨n,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp h
  refine ⟨n,⟨e.symm⟩,?_⟩
  rintro m ⟨f⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr (f.trans e)

theorem theorem_1_3_2_counterexample :
    Finite Empty ∧ ¬∃ n : ℕ, 1 ≤ n ∧ definition_1_3_1_b Empty n := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨n,h,⟨e⟩⟩
  exact (e ⟨0,h⟩).elim

theorem theorem_1_3_2_nonempty (h : Finite α) (a : α) :
    ∃! n : ℕ, 1 ≤ n ∧ definition_1_3_1_b α n := by
  obtain ⟨n,⟨e⟩,hu⟩ := theorem_1_3_2_corrected h
  have := (e.symm a).isLt
  exact ⟨n,⟨by omega,⟨e⟩⟩,fun m hm => hu m hm.2⟩

theorem theorem_1_3_3 : (Ioi (0 : ℕ)).Infinite := by
  have h : range Nat.succ = Ioi 0 := Set.ext fun i => Nat.mem_range_succ i
  rw [← h]
  exact infinite_range_of_injective Nat.succ_injective

theorem p029_l28 (f : Fin m ≃ A) (g : Fin n ≃ B) (hd : Disjoint A B) :
    ∃ e : Fin (m+n) ≃ (A ∪ B : Set α),
      (∀ i, (e (Fin.castAdd n i)).val = (f i).val) ∧
      (∀ j, (e (Fin.natAdd m j)).val = (g j).val) := by
  classical
  let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr f g).trans (Equiv.Set.union hd).symm)
  refine ⟨e, fun i => ?_, fun j => ?_⟩ <;> simp [e]

theorem theorem_1_3_4_a (ha : definition_1_3_1_b A m) (hb : definition_1_3_1_b B n)
    (hd : A ∩ B = ∅) : definition_1_3_1_b (A ∪ B : Set α) (m+n) := by
  obtain ⟨f⟩ := ha
  obtain ⟨g⟩ := hb
  obtain ⟨e,_⟩ := p029_l28 f g (disjoint_iff_inter_eq_empty.mpr hd)
  exact ⟨e⟩

theorem hint_1_3_2_b (f : Fin (n+1) ≃ A) (k : Fin (n+1)) :
    ∃ g : Fin n ≃ (A \ {(f k).val} : Set α), ∀ i, (g i).val = (f (k.succAbove i)).val := by
  let e : {i // i ≠ k} ≃ {x : A // x.val ≠ (f k).val} :=
    f.subtypeEquiv (fun i => not_congr (f.injective.eq_iff.symm.trans Subtype.ext_iff))
  let d : {x : A // x.val ≠ (f k).val} ≃ (A \ {(f k).val} : Set α) :=
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨(finSuccAboveEquiv k).trans (e.trans d),fun _ => rfl⟩

theorem theorem_1_3_4_b (hm : 1 ≤ m) (ha : definition_1_3_1_b A m)
    (hc : C ⊆ A) (h1 : definition_1_3_1_b C 1) :
    definition_1_3_1_b (A \ C : Set α) (m-1) := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨f⟩ := ha
    obtain ⟨e⟩ := h1
    obtain ⟨k,hk⟩ := f.surjective ⟨(e 0).val,hc (e 0).property⟩
    have eq : C = {(f k).val} := by
      rw [hk]
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        rw [Subsingleton.elim i 0] at hi
        exact (congrArg Subtype.val hi).symm
      · exact fun h => (show x = (e 0).val from h).symm ▸ (e 0).property
    rw [eq]
    obtain ⟨g,_⟩ := hint_1_3_2_b f k
    exact ⟨g⟩

theorem theorem_1_3_4_c (hc : C.Infinite) (hb : B.Finite) : (C \ B).Infinite := hc.sdiff hb

theorem theorem_1_3_5_a (h : T ⊆ S) (hs : S.Finite) : T.Finite := by
  induction S, hs using Set.Finite.induction_on generalizing T with
  | empty => rw [subset_empty_iff.mp h]; exact finite_empty
  | @insert a S ha hs ih =>
    by_cases ht : a ∈ T
    · have sub : T \ {a} ⊆ S := fun x hx => (mem_insert_iff.mp (h hx.1)).resolve_left hx.2
      have he : insert a (T \ {a}) = T := by
        ext x
        by_cases e : x = a <;> simp [e,ht]
      rw [← he]
      exact (ih sub).insert a
    · apply ih
      intro x hx
      exact (mem_insert_iff.mp (h hx)).resolve_left (fun e => ht (e ▸ hx))

theorem p029_l48 (h : T ⊆ S) (ht : T.Nonempty) (hs : definition_1_3_1_b S 1) :
    T = S := by
  obtain ⟨a,rfl⟩ := ncard_eq_one.mp ((p028_l60 S 1).mp hs).2
  obtain ⟨x,hx⟩ := ht
  have e : x = a := h hx
  exact Subset.antisymm h (singleton_subset_iff.mpr (e ▸ hx))

theorem theorem_1_3_5_b (h : T ⊆ S) (ht : T.Infinite) : S.Infinite :=
  fun hs => ht (theorem_1_3_5_a h hs)

theorem exercise_1_3_1 (X : Type*) (_hx : Nonempty X) :
    Finite X ↔ ∃ Y : Type, Finite Y ∧ Nonempty (X ≃ Y) := (p029_l03_exists X 1).2

theorem exercise_1_3_2_b (hm : 1 ≤ m) (ha : definition_1_3_1_b A m)
    (hc : C ⊆ A) (h1 : definition_1_3_1_b C 1) :
    definition_1_3_1_b (A \ C : Set α) (m-1) := theorem_1_3_4_b hm ha hc h1

theorem exercise_1_3_2_c (hc : C.Infinite) (hb : B.Finite) :
    (C \ B).Infinite := theorem_1_3_4_c hc hb

abbrev OneBasedLabels := @p028_l46
abbrev HasSize := @definition_1_3_1_b
abbrev EnumerationCardinality := @p028_l60
abbrev EmptySize := @definition_1_3_1_a
abbrev FiniteCharacterization := @definition_1_3_1_c
abbrev InfiniteCharacterization := @definition_1_3_1_d
abbrev ReverseCounting := @p028_l67
abbrev CountByBijection := @p028_l68
abbrev FiniteByBijection := @p029_l03
abbrev CountingViaAnyCarrier := @p029_l03_exists
abbrev UniqueFiniteCount := @theorem_1_3_2_corrected
abbrev NoPositiveEmptyCount := @theorem_1_3_2_counterexample
abbrev UniquePositiveCount := @theorem_1_3_2_nonempty
abbrev PositiveIntegersInfinite := @theorem_1_3_3
abbrev ConcatenateEnumerations := @p029_l28
abbrev DisjointAddition := @theorem_1_3_4_a
abbrev SkipOneLabel := @hint_1_3_2_b
abbrev DeleteSingleton := @theorem_1_3_4_b
abbrev InfiniteMinusFinite := @theorem_1_3_4_c
abbrev FiniteSubsets := @theorem_1_3_5_a
abbrev NonemptySingletonSubset := @p029_l48
abbrev InfiniteSupersets := @theorem_1_3_5_b
abbrev FiniteTransport := @exercise_1_3_1
abbrev RemovalCount := @exercise_1_3_2_b
abbrev RemovalInfinite := @exercise_1_3_2_c

end Bartle.RealAnalysis.Chapter01
