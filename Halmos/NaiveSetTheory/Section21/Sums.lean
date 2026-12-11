import Halmos.NaiveSetTheory.Section21.Tags
import Mathlib.Data.Sigma.Order

namespace Halmos.NaiveSetTheory.Section21
universe u v

abbrev definition_P090L025 {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) := Sum.Lex r s
abbrev WellOrderBinarySum := @definition_P090L025

theorem BinarySumBridge {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) :
    (∀ a b, Relation.ReflGen (WellOrderBinarySum r s) (Sum.inl a) (Sum.inl b) ↔ Relation.ReflGen r a b) ∧
    (∀ a b, Relation.ReflGen (WellOrderBinarySum r s) (Sum.inr a) (Sum.inr b) ↔ Relation.ReflGen s a b) ∧
    (∀ a b, WellOrderBinarySum r s (Sum.inl a) (Sum.inr b)) ∧
    (∀ a b, ¬ WellOrderBinarySum r s (Sum.inr b) (Sum.inl a)) := by
  simp [WellOrderBinarySum,definition_P090L025,Relation.reflGen_iff]

theorem prose_candidate_P090L026 {α : Type u} {β : Type v}
    (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r] [IsWellOrder β s] :
    IsWellOrder (α ⊕ β) (WellOrderBinarySum r s) := inferInstance
abbrev WellOrderBinarySumWellOrdered := @prose_candidate_P090L026

abbrev definition_P090L031 {ι : Type u} {A : ι → Type v}
    (r : ι → ι → Prop) (s : ∀ i, A i → A i → Prop) := Sigma.Lex r s
abbrev WellOrderedFamilySum := @definition_P090L031

theorem FamilySumCarrierBridge {α : Type u} {ι : Type v} (E : ι → Set α)
    (h : Pairwise (fun i j => Disjoint (E i) (E j))) :
    Function.Bijective (Set.sigmaToiUnion E) := Set.sigmaToiUnion_bijective E h

theorem FamilySumOrderBridge {ι : Type u} {A : ι → Type v}
    (r : ι → ι → Prop) (s : ∀ i, A i → A i → Prop) (a b : Sigma A) :
    WellOrderedFamilySum r s a b ↔ r a.1 b.1 ∨ ∃ h : a.1 = b.1, s b.1 (h ▸ a.2) b.2 := Sigma.lex_iff

theorem theorem_P090L034 {ι : Type u} {A : ι → Type v}
    (r : ι → ι → Prop) (s : ∀ i, A i → A i → Prop)
    [IsWellOrder ι r] [∀ i, IsWellOrder (A i) (s i)] : IsWellOrder (Sigma A) (WellOrderedFamilySum r s) := by
  have ha : ∀ i (x : A i), Acc (Sigma.Lex r s) ⟨i,x⟩ := by
    intro i
    apply (IsWellFounded.wf (r := r)).induction i
    intro i ih x
    apply (IsWellFounded.wf (r := s i)).induction x
    intro x ihx
    constructor
    rintro ⟨j,y⟩ h
    cases h with
    | left _ _ h => exact ih j h y
    | right _ _ h => exact ihx y h
  exact {
    wf := ⟨fun ⟨i,x⟩ => ha i x⟩
    trichotomous := fun a b => @Std.Trichotomous.trichotomous _ (Sigma.Lex r s) inferInstance a b }
abbrev WellOrderedFamilySumWellOrdered := @theorem_P090L034

noncomputable abbrev definition_P090L036 {α : Type u} (r : α → α → Prop) [IsWellOrder α r] := Ordinal.type r
noncomputable abbrev OrderTypeOrdinal := @definition_P090L036

theorem prose_candidate_P090L037 {α : Type u} (r : α → α → Prop) [IsWellOrder α r] [Fintype α] :
    OrderTypeOrdinal r = Fintype.card α := Ordinal.type_fintype r
abbrev FiniteOrderTypeEqualsCardinality := @prose_candidate_P090L037

noncomputable abbrev prose_candidate_P090L039 (a b : Ordinal.{u}) := a + b
noncomputable abbrev OrdinalAddition := @prose_candidate_P090L039

theorem OrdinalAdditionBridge (a b : Ordinal.{u}) :
    OrdinalAddition a b = Ordinal.type (Sum.Lex ((· < ·) : a.ToType → a.ToType → Prop)
      ((· < ·) : b.ToType → b.ToType → Prop)) := by simp [OrdinalAddition,prose_candidate_P090L039]

theorem theorem_P090L042 {α β γ δ : Type u}
    {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop} {q : δ → δ → Prop}
    [IsWellOrder α r] [IsWellOrder β s] [IsWellOrder γ t] [IsWellOrder δ q]
    (e : r ≃r t) (f : s ≃r q) : Ordinal.type (Sum.Lex r s) = Ordinal.type (Sum.Lex t q) :=
  (RelIso.sumLexCongr e f).ordinalType_congr
abbrev OrdinalAdditionIndependentOfRepresentatives := @theorem_P090L042

noncomputable def prose_candidate_P090L049 {ι : Type u} (r : ι → ι → Prop) [IsWellOrder ι r]
    (f : ι → Ordinal.{u}) : Ordinal.{u} := by
  letI := WellOrderedFamilySumWellOrdered r (fun i => ((· < ·) : (f i).ToType → (f i).ToType → Prop))
  exact Ordinal.type (Sigma.Lex r (fun i => ((· < ·) : (f i).ToType → (f i).ToType → Prop)))
noncomputable abbrev OrdinalIndexedSum := @prose_candidate_P090L049

def SigmaLexCongr {ι : Type u} {A B : ι → Type v} (r : ι → ι → Prop)
    {s : ∀ i, A i → A i → Prop} {t : ∀ i, B i → B i → Prop}
    (e : ∀ i, s i ≃r t i) : Sigma.Lex r s ≃r Sigma.Lex r t where
  toEquiv := Equiv.sigmaCongrRight (fun i => (e i).toEquiv)
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · intro h
      cases h with
      | left _ _ h => exact Sigma.Lex.left x y h
      | right _ _ h => exact Sigma.Lex.right x y ((e i).map_rel_iff.mp h)
    · intro h
      cases h with
      | left _ _ h => exact Sigma.Lex.left _ _ h
      | right _ _ h => exact Sigma.Lex.right _ _ ((e i).map_rel_iff.mpr h)

theorem theorem_P091L007 {ι : Type u} {A B : ι → Type u} (r : ι → ι → Prop)
    {s : ∀ i, A i → A i → Prop} {t : ∀ i, B i → B i → Prop}
    [IsWellOrder ι r] [∀ i, IsWellOrder (A i) (s i)] [∀ i, IsWellOrder (B i) (t i)]
    (e : ∀ i, s i ≃r t i) :
    letI := WellOrderedFamilySumWellOrdered r s
    letI := WellOrderedFamilySumWellOrdered r t
    Ordinal.type (Sigma.Lex r s) = Ordinal.type (Sigma.Lex r t) := by
  letI := WellOrderedFamilySumWellOrdered r s
  letI := WellOrderedFamilySumWellOrdered r t
  exact (SigmaLexCongr r e).ordinalType_congr
abbrev OrdinalIndexedSumIndependentOfRepresentatives := @theorem_P091L007

theorem theorem_P091L012 (a : Ordinal.{u}) : a + 0 = a := add_zero a
abbrev OrdinalAddZero := @theorem_P091L012
theorem theorem_P091L013 (a : Ordinal.{u}) : 0 + a = a := zero_add a
abbrev OrdinalZeroAdd := @theorem_P091L013
theorem theorem_P091L018 (a : Ordinal.{u}) : (a+1).toZFSet = Section11.Successor a.toZFSet :=
  Ordinal.toZFSet_add_one a
abbrev OrdinalAddOne := @theorem_P091L018
theorem theorem_P091L020 (a b c : Ordinal.{u}) : a+(b+c) = (a+b)+c := (add_assoc a b c).symm
abbrev OrdinalAdditionAssociative := @theorem_P091L020

theorem prose_candidate_P091L021 (a b : Ordinal.{u}) : a < b ↔ ∃ c ≠ 0, b = a+c := by
  constructor
  · intro h
    exact ⟨b-a,Ordinal.sub_ne_zero_iff_lt.mpr h, (Ordinal.add_sub_cancel_of_le h.le).symm⟩
  · rintro ⟨c,hc,rfl⟩
    exact lt_add_of_pos_right a (pos_iff_ne_zero.mpr hc)
abbrev OrdinalLessIffNonzeroRightSummand := @prose_candidate_P091L021

theorem theorem_P091L025 : (1 : Ordinal.{u}) + Ordinal.omega0 = Ordinal.omega0 := Ordinal.one_add_omega0
abbrev OneAddOmega := @theorem_P091L025
theorem theorem_P091L026 : (Ordinal.omega0 : Ordinal.{u}) + 1 ≠ 1 + Ordinal.omega0 := by
  rw [Ordinal.one_add_omega0]
  exact ne_of_gt (lt_add_one _)
abbrev OrdinalAdditionNotCommutative := @theorem_P091L026

end Halmos.NaiveSetTheory.Section21
