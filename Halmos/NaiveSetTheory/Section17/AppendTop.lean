import Halmos.NaiveSetTheory.Section17.PartialUnions
import Mathlib.Data.Sum.Order
import Mathlib.Logic.Equiv.Set

/-! Appending an outside point as the new greatest element. -/
namespace Halmos.NaiveSetTheory.Section17
open scoped InitialSeg PrincipalSeg
universe u
variable {α : Type u}

theorem exercise_P077L024 (P : WellOrdersOnSubsets α) {x : α} (hx : x ∉ P.1) :
    ∃ Q : WellOrdersOnSubsets α, Q.1 = insert x P.1 ∧
      ∃ f : P.2.val ≺i Q.2.val, (∀ a, (f a).val = a.val) ∧ f.top.val = x := by
  classical
  letI := P.2.property
  let e := Equiv.Set.insert hx
  let s : (P.1 ⊕ PUnit) → (P.1 ⊕ PUnit) → Prop := Sum.Lex P.2.val (· < ·)
  let iso : InvImage s e ≃r s := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hw : IsWellOrder ↥(insert x P.1 : Set α) (InvImage s e) := iso.toRelEmbedding.isWellOrder
  let Q : WellOrdersOnSubsets α := ⟨insert x P.1,⟨InvImage s e,hw⟩⟩
  letI := hw
  let inc : P.2.val ≼i Q.2.val := (InitialSeg.leAdd P.2.val ((· < ·) : PUnit → PUnit → Prop)).trans iso.symm.toInitialSeg
  have hval (a : P.1) : (inc a).val = a.val := rfl
  have hns : ¬ Function.Surjective inc := by
    intro hs
    obtain ⟨a,ha⟩ := hs ⟨x,Set.mem_insert _ _⟩
    have he : a.val = x := (hval a).symm.trans (congrArg (fun z : Q.1 => z.val) ha)
    exact hx (he ▸ a.property)
  let f := inc.toPrincipalSeg hns
  have htop : f.top.val ∉ P.1 := by
    intro ht
    have he : f ⟨f.top.val,ht⟩ = f.top := Subtype.ext (hval ⟨f.top.val,ht⟩)
    have hr := f.lt_top ⟨f.top.val,ht⟩
    rw [he] at hr
    exact hw.wf.irrefl.irrefl _ hr
  refine ⟨Q,rfl,f,hval,?_⟩
  exact (Set.mem_insert_iff.mp f.top.property).resolve_right htop
abbrev AppendTopToWellOrder := @exercise_P077L024

theorem theorem_P077L022 (P : WellOrdersOnSubsets α)
    (hm : ∀ Q, PartialWellOrderExtension P Q → PartialWellOrderExtension Q P) : P.1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨Q,hQ,f,hf,_⟩ := exercise_P077L024 P hx
  letI := Q.2.property
  have hpq : PartialWellOrderExtension P Q := ⟨(f : P.2.val ≼i Q.2.val),hf⟩
  have hxq : x ∈ Q.1 := hQ.symm ▸ Set.mem_insert x P.1
  exact hx (PartialWellOrderExtensionSubset (hm Q hpq) hxq)
abbrev MaximalPartialWellOrderCoversCarrier := @theorem_P077L022

theorem theorem_P076L041 (α : Type u) : ∃ r : α → α → Prop, IsWellOrder α r :=
  ⟨WellOrderingRel,inferInstance⟩
abbrev WellOrdering := theorem_P076L041

end Halmos.NaiveSetTheory.Section17
