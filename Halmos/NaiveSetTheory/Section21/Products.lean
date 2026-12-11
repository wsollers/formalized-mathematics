import Halmos.NaiveSetTheory.Section21.Sums
import Mathlib.SetTheory.Ordinal.Principal

namespace Halmos.NaiveSetTheory.Section21
universe u v
open scoped Ordinal

abbrev definition_P091L037 {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) :=
  InvImage (Prod.Lex s r) Prod.swap
abbrev WellOrderProduct := @definition_P091L037

def ProductRepeatedSumIso {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) :
    WellOrderProduct r s ≃r Sigma.Lex s (fun _ : β => r) where
  toEquiv := {
    toFun := fun x => ⟨x.2,x.1⟩
    invFun := fun x => (x.2,x.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [Sigma.lex_iff,WellOrderProduct,definition_P091L037,InvImage,Prod.lex_def]

theorem prose_candidate_P091L036 {α : Type u} {β : Type v}
    (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r] [IsWellOrder β s] :
    Nonempty (WellOrderProduct r s ≃r Sigma.Lex s (fun _ : β => r)) ∧
      IsWellOrder (α × β) (WellOrderProduct r s) := by
  letI := WellOrderedFamilySumWellOrdered s (fun _ : β => r)
  exact ⟨⟨ProductRepeatedSumIso r s⟩,(ProductRepeatedSumIso r s).toRelEmbedding.isWellOrder⟩
abbrev WellOrderProductIsRepeatedSum := @prose_candidate_P091L036

noncomputable abbrev prose_candidate_P091L042 (a b : Ordinal.{u}) := a * b
noncomputable abbrev OrdinalMultiplication := @prose_candidate_P091L042

theorem OrdinalMultiplicationBridge {α β : Type u} (r : α → α → Prop) (s : β → β → Prop)
    [IsWellOrder α r] [IsWellOrder β s] :
    letI := (WellOrderProductIsRepeatedSum r s).2
    Ordinal.type (WellOrderProduct r s) = OrdinalMultiplication (Ordinal.type r) (Ordinal.type s) := by
  letI := (WellOrderProductIsRepeatedSum r s).2
  exact (RelIso.preimage (Equiv.prodComm α β) (Prod.Lex s r)).ordinalType_congr.trans (Ordinal.type_prod_lex r s)

theorem prose_candidate_P091L043 {α β γ δ : Type u}
    {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop} {q : δ → δ → Prop}
    [IsWellOrder α r] [IsWellOrder β s] [IsWellOrder γ t] [IsWellOrder δ q]
    (e : r ≃r t) (f : s ≃r q) :
    letI := (WellOrderProductIsRepeatedSum r s).2
    letI := (WellOrderProductIsRepeatedSum t q).2
    Ordinal.type (WellOrderProduct r s) = Ordinal.type (WellOrderProduct t q) := by
  rw [OrdinalMultiplicationBridge,OrdinalMultiplicationBridge,e.ordinalType_congr,f.ordinalType_congr]
abbrev OrdinalProductIndependentOfRepresentatives := @prose_candidate_P091L043

theorem theorem_P092L013 (a : Ordinal.{u}) : a*0 = 0 := mul_zero a
abbrev OrdinalMulZero := @theorem_P092L013
theorem theorem_P092L014 (a : Ordinal.{u}) : 0*a = 0 := zero_mul a
abbrev OrdinalZeroMul := @theorem_P092L014
theorem theorem_P092L015 (a : Ordinal.{u}) : a*1 = a := mul_one a
abbrev OrdinalMulOne := @theorem_P092L015
theorem theorem_P092L016 (a : Ordinal.{u}) : 1*a = a := one_mul a
abbrev OrdinalOneMul := @theorem_P092L016
theorem theorem_P092L019 (a b c : Ordinal.{u}) : a*(b*c) = (a*b)*c := (mul_assoc a b c).symm
abbrev OrdinalMultiplicationAssociative := @theorem_P092L019
theorem theorem_P092L024 (a b c : Ordinal.{u}) : a*(b+c) = a*b+a*c := mul_add a b c
abbrev OrdinalLeftDistributive := @theorem_P092L024
theorem theorem_P092L026 (a b : Ordinal.{u}) : a*b = 0 ↔ a=0 ∨ b=0 := mul_eq_zero
abbrev OrdinalProductZeroIffFactorZero := @theorem_P092L026
noncomputable abbrev notation_P092L028 (a b c : Ordinal.{u}) := a*b+a*c
noncomputable abbrev OrdinalArithmeticPrecedence := @notation_P092L028

theorem theorem_P092L034 : (2 : Ordinal.{u}) * ω = ω := Ordinal.natCast_mul_omega0 (by decide : 0 < 2)
abbrev TwoMulOmega := @theorem_P092L034

theorem OmegaTwiceArithmeticBridge :
    (Section19.OmegaTwice : ZFSet.{u}) = ((ω : Ordinal.{u}) * 2).toZFSet := by
  have hmul : (ω : Ordinal.{u}) * 2 = ω + ω := by rw [Ordinal.mul_two]
  rw [hmul]
  ext x
  change x ∈ (ZFSet.omega ∪ ZFSet.range Section19.OmegaIterate : ZFSet.{u}) ↔ _
  rw [ZFSet.mem_union,ZFSet.mem_range,← Section19.OmegaOrdinalBridge,Ordinal.mem_toZFSet_iff,
    Ordinal.mem_toZFSet_iff]
  constructor
  · rintro (⟨a,ha,hx⟩ | ⟨n,hx⟩)
    · exact ⟨a,ha.trans_le le_self_add,hx⟩
    · exact ⟨ω+n,(add_lt_add_iff_left (ω : Ordinal.{u})).mpr (Ordinal.natCast_lt_omega0 n),
        (Section19.OmegaIterateOrdinalBridge n).symm.trans hx⟩
  · rintro ⟨a,ha,rfl⟩
    by_cases h : a < ω
    · exact Or.inl ⟨a,h,rfl⟩
    · have hh : a - ω < ω := (Ordinal.sub_lt_of_le (le_of_not_gt h)).mpr ha
      obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp hh
      refine Or.inr ⟨n,?_⟩
      rw [Section19.OmegaIterateOrdinalBridge,← hn,Ordinal.add_sub_cancel_of_le (le_of_not_gt h)]

theorem theorem_P092L035 :
    (ω : Ordinal.{u}) * 2 = ω + ω ∧ (ω : Ordinal.{u}) < ω*2 ∧
    (Section19.OmegaTwice : ZFSet.{u}) = ((ω : Ordinal.{u}) * 2).toZFSet :=
  ⟨Ordinal.mul_two _,by rw [Ordinal.mul_two]; exact lt_add_of_pos_right _ Ordinal.omega0_pos,OmegaTwiceArithmeticBridge⟩
abbrev OmegaMulTwoGreaterThanOmega := @theorem_P092L035

theorem theorem_P092L033 : (2 : Ordinal.{u}) * ω ≠ ω * 2 := by
  rw [TwoMulOmega]
  exact ne_of_lt OmegaMulTwoGreaterThanOmega.2.1
abbrev OrdinalMultiplicationNotCommutative := @theorem_P092L033

theorem theorem_P092L035O02 :
    ((1 : Ordinal.{u})+1)*ω ≠ 1*ω+1*ω := by
  have htwo : (1 : Ordinal.{u})+1=2 := by norm_num
  rw [htwo,TwoMulOmega,one_mul,← Ordinal.mul_two]
  exact ne_of_lt OmegaMulTwoGreaterThanOmega.2.1
abbrev OrdinalRightDistributivityFails := @theorem_P092L035O02

end Halmos.NaiveSetTheory.Section21
