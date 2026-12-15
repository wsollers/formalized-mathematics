import Zorich.MathematicalAnalysis1.Chapter01.SetAxioms
import Mathlib.Data.Nat.Find

/-! §1.4.2 and Exercise 3. Separate the intersection inside one inductive set.
Successor cancellation uses the union of a transitive successor, not foundation. -/

namespace Zorich.MathematicalAnalysis1.Chapter01

noncomputable section

open ZFSet
universe u

def p050_l07 : ZFSet.{u} :=
  omega.sep (fun x => ∀ M : ZFSet.{u}, p050_l04 M → x ∈ M)

theorem p050_l09 :
    p050_l04 p050_l07.{u} ∧ ∀ M : ZFSet.{u}, p050_l04 M → p050_l07 ⊆ M := by
  refine ⟨⟨mem_sep.mpr ⟨omega_zero,fun M h => h.1⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,b⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨omega_succ a,fun M h => h.2 x (b M h)⟩
  · exact fun M h _ hx => (mem_sep.mp hx).2 M h

private theorem setInduction (P : ZFSet.{u} → Prop) (z : P ∅)
    (step : ∀ x ∈ p050_l07, P x → P (insert x x)) :
    ∀ x ∈ p050_l07, P x := by
  have closed : p050_l04 (p050_l07.sep P) := by
    refine ⟨mem_sep.mpr ⟨p050_l09.1.1,z⟩,fun x hx => ?_⟩
    obtain ⟨a,b⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨p050_l09.1.2 _ a,step x a b⟩
  exact fun _ hx => (mem_sep.mp (p050_l09.2 _ closed hx)).2

private def numeral : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (numeral n) (numeral n)

theorem p050_l10 :
    numeral.{u} 0 = ∅ ∧ numeral.{u} 1 = {∅} ∧ numeral.{u} 2 = {∅, {∅}} := by
  have one : numeral.{u} 1 = {∅} := by
    change insert (∅ : ZFSet.{u}) ∅ = {∅}
    apply ZFSet.ext; simp
  refine ⟨rfl,one,?_⟩
  change insert (numeral 1) (numeral 1) = _
  rw [one]
  apply ZFSet.ext; simp [or_comm]

theorem p050_l19 (x : ZFSet.{u}) : x ∈ p050_l07 ↔ ∃ n, numeral n = x := by
  constructor
  · exact setInduction (fun z => ∃ n, numeral n = z) ⟨0,rfl⟩
      (fun _ _ ⟨n,e⟩ => ⟨n+1,by rw [← e]; rfl⟩) x
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact p050_l09.1.1
    | succ n ih => exact p050_l09.1.2 _ ih

private theorem hereditary (x : ZFSet.{u}) (hx : x ∈ p050_l07) :
    (∀ y ∈ x, y ⊆ x) ∧ x ∉ x := by
  refine setInduction (fun z => (∀ y ∈ z, y ⊆ z) ∧ z ∉ z)
    ⟨fun y h => (notMem_empty y h).elim,notMem_empty _⟩ ?_ x hx
  rintro z _ ⟨t,n⟩
  constructor
  · intro y hy a ha
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp hy with rfl|h
    · exact ha
    · exact t y h ha
  · intro h
    rcases mem_insert_iff.mp h with e|e
    · apply n
      have hz : z ∈ insert z z := mem_insert _ _
      rwa [e] at hz
    · exact n (t _ e (mem_insert _ _))

private theorem undoSuccessor (x : ZFSet.{u}) (hx : x ∈ p050_l07) :
    ⋃₀ (insert x x) = x := by
  apply ZFSet.ext
  intro a
  rw [mem_sUnion]
  constructor
  · rintro ⟨y,h,k⟩
    rcases mem_insert_iff.mp h with rfl|h'
    · exact k
    · exact (hereditary _ hx).1 y h' k
  · exact fun h => ⟨x,mem_insert _ _,h⟩

theorem exercise_1_4_3_a_1 (x y : ZFSet.{u}) (h : x = y) : insert x x = insert y y :=
  congrArg (fun a => insert a a) h

theorem exercise_1_4_3_a_2 (x : ZFSet.{u}) : insert x x ≠ ∅ := by
  intro h
  have m := mem_insert x x
  rw [h] at m
  exact notMem_empty x m

theorem exercise_1_4_3_a_3 (x y : ZFSet.{u}) (hx : x ∈ p050_l07) (hy : y ∈ p050_l07)
    (h : insert x x = insert y y) : x = y :=
  (undoSuccessor x hx).symm.trans ((congrArg (fun z : ZFSet.{u} => ⋃₀ z) h).trans
    (undoSuccessor y hy))

theorem exercise_1_4_3_a_4 :
    ∀ x ∈ p050_l07.{u}, x ≠ ∅ → ∃ y ∈ p050_l07, x = insert y y :=
  setInduction (fun x => x ≠ ∅ → ∃ y ∈ p050_l07, x = insert y y)
    (fun h => (h rfl).elim) (fun y hy _ _ => ⟨y,hy,rfl⟩)

private theorem numeralCard (n : ℕ) : card (numeral.{u} n) = n := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    have hn : numeral.{u} n ∈ p050_l07 := (p050_l19 _).mpr ⟨n,rfl⟩
    rw [numeral,card_insert (hereditary _ hn).2,ih,Nat.cast_succ]

private theorem stepCard (x : ZFSet.{u}) (hx : x ∈ p050_l07) :
    card (insert x x) = card x + 1 := card_insert (hereditary _ hx).2

theorem exercise_1_4_3_b_1 (x : ZFSet.{u}) : card x ≤ card (insert x x) :=
  card_mono (fun _ h => mem_insert_of_mem x h)

theorem exercise_1_4_3_b_2 (x : ZFSet.{u}) (hx : x ∈ p050_l07) :
    card ∅ < card (insert x x) := by
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp hx
  rw [card_empty,stepCard _ hx,numeralCard,← Nat.cast_succ]
  exact_mod_cast Nat.succ_pos n

theorem exercise_1_4_3_b_3 (x y : ZFSet.{u}) (hx : x ∈ p050_l07) (hy : y ∈ p050_l07) :
    card x < card y ↔ card (insert x x) < card (insert y y) := by
  obtain ⟨m,rfl⟩ := (p050_l19 _).mp hx
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp hy
  rw [stepCard _ hx,stepCard _ hy,numeralCard,numeralCard,← Nat.cast_succ,← Nat.cast_succ,
    Nat.cast_lt,Nat.cast_lt,Nat.succ_lt_succ_iff]

theorem exercise_1_4_3_b_4 (x : ZFSet.{u}) (hx : x ∈ p050_l07) :
    card x < card (insert x x) := by
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp hx
  rw [stepCard _ hx,numeralCard,← Nat.cast_succ,Nat.cast_lt]
  exact Nat.lt_succ_self _

theorem exercise_1_4_3_b_5 (x y : ZFSet.{u}) (hx : x ∈ p050_l07)
    (h : card x < card y) : card (insert x x) ≤ card y := by
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp hx
  rw [stepCard _ hx,numeralCard,Cardinal.natCast_add_one_le_iff]
  rwa [numeralCard] at h

theorem exercise_1_4_3_b_6 (x y : ZFSet.{u}) (hx : x ∈ p050_l07) (hy : y ∈ p050_l07) :
    x = y ↔ card x = card y := by
  refine ⟨congrArg card,?_⟩
  obtain ⟨m,rfl⟩ := (p050_l19 _).mp hx
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp hy
  rw [numeralCard,numeralCard]
  exact fun h => congrArg numeral (Nat.cast_injective h)

private theorem numeralSub {m n : ℕ} (h : m ≤ n) : numeral.{u} m ⊆ numeral n := by
  induction h with
  | refl => exact fun _ e => e
  | step _ ih => exact fun _ e => mem_insert_of_mem _ (ih e)

theorem exercise_1_4_3_b_7 (x y : ZFSet.{u}) (hx : x ∈ p050_l07) (hy : y ∈ p050_l07) :
    x ⊆ y ∨ y ⊆ x := by
  obtain ⟨m,rfl⟩ := (p050_l19 _).mp hx
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp hy
  exact (le_total m n).imp numeralSub numeralSub

theorem exercise_1_4_3_c_obstruction :
    (∅ : ZFSet.{u}) ⊆ p050_l07 ∧ ¬ ∃ x ∈ (∅ : ZFSet.{u}), ∀ y ∈ (∅ : ZFSet.{u}), card x ≤ card y :=
  ⟨empty_subset _,fun ⟨x,h,_⟩ => notMem_empty x h⟩

theorem exercise_1_4_3_c_corrected (X : ZFSet.{u}) (sub : X ⊆ p050_l07) (h : X.Nonempty) :
    ∃ x ∈ X, ∀ y ∈ X, card x ≤ card y := by
  classical
  obtain ⟨z,hz⟩ := h
  obtain ⟨m,rfl⟩ := (p050_l19 _).mp (sub hz)
  have ex : ∃ n, numeral n ∈ X := ⟨m,hz⟩
  refine ⟨numeral (Nat.find ex),Nat.find_spec ex,fun y hy => ?_⟩
  obtain ⟨n,rfl⟩ := (p050_l19 _).mp (sub hy)
  exact card_mono (numeralSub (Nat.find_min' ex hy))

abbrev LeastInductiveSet := @p050_l07
abbrev LeastInductiveProperty := @p050_l09
abbrev FirstOrdinals := @p050_l10
abbrev OrdinalEnumeration := @p050_l19
abbrev SuccessorCongruence := @exercise_1_4_3_a_1
abbrev SuccessorNonempty := @exercise_1_4_3_a_2
abbrev SuccessorCancellation := @exercise_1_4_3_a_3
abbrev NaturalPredecessor := @exercise_1_4_3_a_4
abbrev CardinalWeakGrowth := @exercise_1_4_3_b_1
abbrev PositiveSuccessorCard := @exercise_1_4_3_b_2
abbrev CompareSuccessors := @exercise_1_4_3_b_3
abbrev CardinalStrictGrowth := @exercise_1_4_3_b_4
abbrev NoIntermediateSize := @exercise_1_4_3_b_5
abbrev NaturalExtensionalSize := @exercise_1_4_3_b_6
abbrev ComparableNaturalSets := @exercise_1_4_3_b_7
abbrev EmptyNaturalFamily := @exercise_1_4_3_c_obstruction
abbrev LeastNaturalSize := @exercise_1_4_3_c_corrected

end

end Zorich.MathematicalAnalysis1.Chapter01
