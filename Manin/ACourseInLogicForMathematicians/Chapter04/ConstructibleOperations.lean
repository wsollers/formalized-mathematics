import Mathlib.SetTheory.ZFC.Basic

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter04

open ZFSet
universe u

def item_4_1_1_F1 (x y : ZFSet) : ZFSet := {x,y}
abbrev PairOperation := @item_4_1_1_F1

def item_4_1_1_F2 (x y : ZFSet) : ZFSet := x \ y
abbrev DifferenceOperation := @item_4_1_1_F2

abbrev item_4_1_1_F3 := ZFSet.prod
abbrev ProductOperation := @item_4_1_1_F3

def item_4_1_1_F4 (x : ZFSet) := (⋃₀ (⋃₀ x : ZFSet) : ZFSet).sep fun a => ∃ b, pair a b ∈ x
abbrev DomainOperation := @item_4_1_1_F4

def item_4_1_1_F5 (x : ZFSet) := pairSep (· ∈ ·) x x
abbrev RestrictedMembership := @item_4_1_1_F5

def item_4_1_1_closed {A : Type*} (U : Set (A → A)) (D : Set (A → A → A)) (S : Set A) :=
  (∀ f ∈ U, ∀ x ∈ S, f x ∈ S) ∧ ∀ g ∈ D, ∀ x ∈ S, ∀ y ∈ S, g x y ∈ S
abbrev OperationClosed := @item_4_1_1_closed

theorem item_4_1_1_least {A : Type*} (U : Set (A → A)) (D : Set (A → A → A)) (X : Set A) :
    ∃ J : Set A, X ⊆ J ∧ item_4_1_1_closed U D J ∧
    ∀ S, X ⊆ S → item_4_1_1_closed U D S → J ⊆ S := by
  let J := {x | ∀ S, X ⊆ S → item_4_1_1_closed U D S → x ∈ S}
  refine ⟨J, fun _ h _ s _ => s h, ⟨?_, ?_⟩, fun S s c _ h => h S s c⟩
  · exact fun f hf x hx S s c => c.1 f hf x (hx S s c)
  · exact fun g hg x hx y hy S s c => c.2 g hg x (hx S s c) y (hy S s c)
abbrev LeastClosedClass := @item_4_1_1_least

theorem item_4_2_4_c (C : ZFSet → Prop) (trans : ∀ x, C x → ∀ y ∈ x, C y) {z : ZFSet} (hz : C z)
    (P Q : ZFSet → Prop) (agree : ∀ x, C x → (P x ↔ Q x)) :
    ((∀ x ∈ z, P x) ↔ ∀ x ∈ z, C x → Q x) ∧ ((∃ x ∈ z, P x) ↔ ∃ x ∈ z, C x ∧ Q x) := by
  constructor
  · exact ⟨fun h x hx cx => (agree x cx).mp (h x hx), fun h x hx =>
      (agree x (trans _ hz x hx)).mpr (h x hx (trans _ hz x hx))⟩
  · exact ⟨fun ⟨x,hx,p⟩ => ⟨x,hx,trans _ hz x hx,(agree x (trans _ hz x hx)).mp p⟩,
      fun ⟨x,hx,cx,q⟩ => ⟨x,hx,(agree x cx).mpr q⟩⟩
abbrev BoundedQuantifierAgreement := @item_4_2_4_c

theorem item_4_5_2 (x y z : ZFSet) : z = item_4_1_1_F1 x y ↔
    (∀ u ∈ z, u = x ∨ u = y) ∧ x ∈ z ∧ y ∈ z := by
  constructor
  · rintro rfl
    exact ⟨fun _ => mem_pair.mp, mem_pair.mpr (.inl rfl), mem_pair.mpr (.inr rfl)⟩
  · rintro ⟨hz,hx,hy⟩
    apply ZFSet.ext
    intro u
    rw [item_4_1_1_F1, mem_pair]
    exact ⟨hz u, fun h => h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩
abbrev PairSpecification := @item_4_5_2

theorem item_4_5_3 (x y z : ZFSet) : z = item_4_1_1_F2 x y ↔
    (∀ u ∈ z, u ∈ x ∧ u ∉ y) ∧ ∀ u ∈ x, u ∉ y → u ∈ z := by
  constructor
  · rintro rfl
    exact ⟨fun _ => mem_sdiff.mp, fun _ hx hy => mem_sdiff.mpr ⟨hx,hy⟩⟩
  · rintro ⟨h,k⟩
    exact ZFSet.ext fun u => (show u ∈ z ↔ u ∈ x ∧ u ∉ y from
      ⟨h u, fun t => k u t.1 t.2⟩).trans mem_sdiff.symm
abbrev DifferenceSpecification := @item_4_5_3

theorem item_4_5_4 (x y z : ZFSet) : z = item_4_1_1_F3 x y ↔
    (∀ a ∈ x, ∀ b ∈ y, pair a b ∈ z) ∧ (∀ t ∈ z, ∃ a ∈ x, ∃ b ∈ y, t = pair a b) := by
  constructor
  · rintro rfl
    exact ⟨fun _ ha _ hb => pair_mem_prod.mpr ⟨ha,hb⟩, fun _ => mem_prod.mp⟩
  · rintro ⟨h,k⟩
    apply ZFSet.ext
    intro t
    refine ⟨fun ht => mem_prod.mpr (k _ ht), ?_⟩
    intro ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp ht
    exact h a ha b hb
abbrev ProductSpecification := @item_4_5_4

theorem p178_l34 {u v y : ZFSet} (h : pair u v ∈ y) : u ∈ ⋃₀ (⋃₀ y : ZFSet) ∧ v ∈ ⋃₀ (⋃₀ y : ZFSet) := by
  have m : ({u,v} : ZFSet) ∈ ⋃₀ y := mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) h
  exact ⟨mem_sUnion_of_mem (mem_pair.mpr (.inl rfl)) m, mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) m⟩
abbrev CoordinatesInDoubleUnion := @p178_l34

end Manin.ACourseInLogicForMathematicians.Chapter04
