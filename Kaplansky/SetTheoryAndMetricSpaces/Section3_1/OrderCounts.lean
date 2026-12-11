import Kaplansky.SetTheoryAndMetricSpaces.Section3_1.Examples
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_1
open Function Cardinal
universe u

theorem exercise_10 (α : Type u) [Infinite α] :
    #{r : α → α → Prop // IsPartialOrder α r} = 2 ^ #α ∧
    #{r : α → α → Prop // IsLinearOrder α r} = 2 ^ #α ∧
    #{r : α → α → Prop // IsWellOrder α r} = 2 ^ #α := by
  classical
  obtain ⟨base, hw⟩ := theorem_22 α
  letI := base
  letI := hw
  have upper (P : (α → α → Prop) → Prop) : #{r // P r} ≤ 2 ^ #α := by
    calc
      _ ≤ #(α → α → Prop) := Cardinal.mk_subtype_le _
      _ = 2 ^ #α := by
        simp only [Cardinal.mk_arrow, Cardinal.mk_Prop, Cardinal.lift_two, Cardinal.lift_id,
          Cardinal.lift_uzero]
        rw [← Cardinal.power_mul, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)]
  let F : Equiv.Perm α → {r : α → α → Prop // IsWellOrder α r} := fun e =>
    ⟨fun a b => e a < e b, (RelIso.preimage e (· < ·)).toRelEmbedding.isWellOrder⟩
  have hi : Injective F := by
    intro e g he
    have hr := congrArg Subtype.val he
    let G : (fun a b => e a < e b) ≃r ((· < ·) : α → α → Prop) :=
      { g with map_rel_iff' := fun {a b} => (congrFun (congrFun hr a) b).symm.to_iff }
    apply Equiv.ext
    intro a
    exact (RelIso.preimage e (· < ·)).toInitialSeg.eq G.toInitialSeg a
  have hW : #{r : α → α → Prop // IsWellOrder α r} = 2 ^ #α :=
    le_antisymm (upper _) ((Cardinal.mk_perm_eq_two_power (α := α)) ▸ Cardinal.mk_le_of_injective hi)
  let G : {r : α → α → Prop // IsWellOrder α r} →
      {r : α → α → Prop // IsLinearOrder α r} := fun r => by
    letI : IsWellOrder α r.val := r.property
    letI := IsWellOrder.linearOrder r.val
    exact ⟨fun a b => a = b ∨ r.val a b, inferInstance⟩
  have hg : Injective G := by
    intro r s h
    apply Subtype.ext
    funext a b
    have he : (a = b ∨ r.val a b) = (a = b ∨ s.val a b) :=
      congrFun (congrFun (congrArg Subtype.val h) a) b
    by_cases hab : a = b
    · subst b
      have hr := r.property.wf.irrefl.irrefl a
      have hs := s.property.wf.irrefl.irrefl a
      exact propext ⟨fun h => (hr h).elim, fun h => (hs h).elim⟩
    · simpa only [hab, false_or] using he
  have hL : #{r : α → α → Prop // IsLinearOrder α r} = 2 ^ #α :=
    le_antisymm (upper _) (hW ▸ Cardinal.mk_le_of_injective hg)
  let H : {r : α → α → Prop // IsLinearOrder α r} →
      {r : α → α → Prop // IsPartialOrder α r} := fun r => ⟨r.val, r.property.toIsPartialOrder⟩
  have hh : Injective H := fun r s h => Subtype.ext (congrArg (fun r : {r : α → α → Prop // IsPartialOrder α r} => r.val) h)
  exact ⟨le_antisymm (upper _) (hL ▸ Cardinal.mk_le_of_injective hh), hL, hW⟩
abbrev CardinalityOfOrders := exercise_10

end Kaplansky.SetTheoryAndMetricSpaces.Section3_1
