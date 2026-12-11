import Halmos.NaiveSetTheory.Section17.Cofinal

/-! Well-order relations on subsets of one fixed ambient type. -/
namespace Halmos.NaiveSetTheory.Section17
open scoped InitialSeg PrincipalSeg
universe u

abbrev definition_P077L013 (α : Type u) := Σ A : Set α, {r : A → A → Prop // IsWellOrder A r}
abbrev WellOrdersOnSubsets := definition_P077L013
def PartialWellOrderExtension {α : Type u} (P Q : WellOrdersOnSubsets α) : Prop :=
  ∃ e : P.2.val ≼i Q.2.val, ∀ x, (e x).val = x.val
def PartialWellOrderContinuation {α : Type u} (Q P : WellOrdersOnSubsets α) : Prop :=
  ∃ e : P.2.val ≺i Q.2.val, ∀ x, (e x).val = x.val

theorem PartialWellOrderEqOfSurjective {α : Type u} {P Q : WellOrdersOnSubsets α}
    (e : P.2.val ≼i Q.2.val) (he : ∀ x, (e x).val = x.val) (hs : Function.Surjective e) : P = Q := by
  rcases P with ⟨A,⟨r,hr⟩⟩
  rcases Q with ⟨B,⟨s,hswo⟩⟩
  have hab : A ⊆ B := by
    intro x hx
    have hh := (e ⟨x,hx⟩).property
    simpa only [he] using hh
  have hba : B ⊆ A := by
    intro x hx
    obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
    have hv : y.val = x := (he y).symm.trans (congrArg (fun z : B => z.val) hy)
    exact hv ▸ y.property
  have hAB := Set.Subset.antisymm hab hba
  subst B
  have hi (x : A) : e x = x := Subtype.ext (he x)
  have hrs : r = s := by
    funext x y
    apply propext
    have hh := e.map_rel_iff (a := x) (b := y)
    simpa only [hi] using hh.symm
  subst s
  rfl
theorem PartialWellOrderExtensionRefl {α : Type u} (P : WellOrdersOnSubsets α) :
    PartialWellOrderExtension P P := ⟨InitialSeg.refl P.2.val,fun _ => rfl⟩
theorem PartialWellOrderExtensionTrans {α : Type u} {P Q R : WellOrdersOnSubsets α}
    (hpq : PartialWellOrderExtension P Q) (hqr : PartialWellOrderExtension Q R) : PartialWellOrderExtension P R := by
  obtain ⟨e,he⟩ := hpq
  obtain ⟨f,hf⟩ := hqr
  exact ⟨e.trans f,fun x => (hf (e x)).trans (he x)⟩
theorem PartialWellOrderExtensionAntisymm {α : Type u} {P Q : WellOrdersOnSubsets α}
    (hpq : PartialWellOrderExtension P Q) (hqp : PartialWellOrderExtension Q P) : P = Q := by
  obtain ⟨e,he⟩ := hpq
  obtain ⟨f,hf⟩ := hqp
  exact PartialWellOrderEqOfSurjective e he (fun y => ⟨f y,Subtype.ext ((he (f y)).trans (hf y))⟩)
theorem PartialWellOrderContinuationBridge {α : Type u} (P Q : WellOrdersOnSubsets α) :
    PartialWellOrderExtension P Q ↔ P = Q ∨ PartialWellOrderContinuation Q P := by
  classical
  constructor
  · rintro ⟨e,he⟩
    by_cases hs : Function.Surjective e
    · exact Or.inl (PartialWellOrderEqOfSurjective e he hs)
    · letI := Q.2.property
      exact Or.inr ⟨e.toPrincipalSeg hs,he⟩
  · rintro (rfl | ⟨e,he⟩)
    · exact PartialWellOrderExtensionRefl P
    · letI := Q.2.property
      exact ⟨(e : P.2.val ≼i Q.2.val),he⟩
theorem theorem_P077L015 {α : Type u} : IsPartialOrder (WellOrdersOnSubsets α) PartialWellOrderExtension where
  refl := PartialWellOrderExtensionRefl
  trans _ _ _ := PartialWellOrderExtensionTrans
  antisymm _ _ := PartialWellOrderExtensionAntisymm
abbrev ContinuationReflexiveClosureOrdersPartialWellOrders := @theorem_P077L015
abbrev PartialWellOrderOrder (α : Type u) : PartialOrder (WellOrdersOnSubsets α) where
  le := PartialWellOrderExtension
  le_refl := PartialWellOrderExtensionRefl
  le_trans _ _ _ := PartialWellOrderExtensionTrans
  le_antisymm _ _ := PartialWellOrderExtensionAntisymm

theorem theorem_P077L016 {α : Type u} :
    (∃ P : WellOrdersOnSubsets α, P.1 = ∅) ∧ ∀ x : α, ∃ P : WellOrdersOnSubsets α, P.1 = {x} :=
  ⟨⟨⟨∅,⟨WellOrderingRel,inferInstance⟩⟩,rfl⟩,
    fun x => ⟨⟨{x},⟨WellOrderingRel,inferInstance⟩⟩,rfl⟩⟩
abbrev PartialWellOrdersContainEmpty := @theorem_P077L016

end Halmos.NaiveSetTheory.Section17
