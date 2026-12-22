import Mathlib.Computability.RE

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter05

theorem item_5_2_2_suc : Primrec Nat.succ := Primrec.succ
abbrev PositiveSuccessor := @item_5_2_2_suc

theorem item_5_2_2_one {A : Type} [Primcodable A] : Primrec (fun _ : A => (0 : ℕ)) := Primrec.const _
abbrev ConstantOne := @item_5_2_2_one

theorem item_5_3_2_a : Primrec (fun p : ℕ × ℕ => (p.1+p.2).succ) :=
  Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
abbrev PositiveAddition := @item_5_3_2_a

theorem item_5_3_3_a : Primrec (fun p : ℕ × ℕ => Nat.pred (p.1.succ*p.2.succ)) :=
  Primrec.pred.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
abbrev PositiveMultiplication := @item_5_3_3_a

theorem item_5_3_4_a : Primrec Nat.pred := Primrec.pred
abbrev TruncatedPredecessor := @item_5_3_4_a

theorem item_5_3_4_b : Primrec (fun p : ℕ × ℕ => Nat.pred (p.1-p.2)) :=
  Primrec.pred.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
abbrev PositiveSubtraction := @item_5_3_4_b

theorem item_5_3_6 (a b k : ℕ) : Primrec (fun x : ℕ => if x ≤ k then a else b) :=
  Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const k)) (Primrec.const a) (Primrec.const b)
abbrev PositiveStep := @item_5_3_6

theorem item_5_3_7 : Primrec (fun p : ℕ × ℕ => p.2 % p.1.succ) :=
  Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp Primrec.fst)
abbrev PositiveRemainder := @item_5_3_7

theorem item_5_3_9 : Primrec (fun p : ℕ × ℕ => Nat.pred (p.2.succ / p.1.succ)) :=
  Primrec.pred.comp (Primrec.nat_div.comp (Primrec.succ.comp Primrec.snd) (Primrec.succ.comp Primrec.fst))
abbrev PositiveQuotient := @item_5_3_9

theorem item_5_3_11 : Primrec₂ (@min ℕ _) ∧ Primrec₂ (@max ℕ _) := ⟨Primrec.nat_min, Primrec.nat_max⟩
abbrev PositiveExtrema := @item_5_3_11

abbrev item_5_4_1 {A : Type} [Primcodable A] (p : A → Prop) := REPred p
abbrev Enumerable := @item_5_4_1

theorem item_5_4_1_domain {A B : Type} [Primcodable A] [Primcodable B] {f : A → Part B} (hf : Partrec f) :
    item_5_4_1 (fun x => (f x).Dom) := hf.dom_re
abbrev DomainEnumerable := @item_5_4_1_domain

def item_5_4_13 {A : Type} [Primcodable A] (p : A → Prop) := item_5_4_1 p ∧ item_5_4_1 (fun x => ¬p x)
abbrev DecidableByEnumeration := @item_5_4_13

theorem item_5_4_14_ac {A : Type} [Primcodable A] (p : A → Prop) : ComputablePred p ↔ item_5_4_13 p :=
  ComputablePred.computable_iff_re_compl_re'
abbrev PostCriterion := @item_5_4_14_ac

def item_5_5_7_total (E : ℕ → Set ℕ) (p : ℕ × ℕ) := p.1 ∈ E p.2
abbrev FamilyTotalSpace := @item_5_5_7_total

def item_5_5_7_versal (E : ℕ → Set ℕ) := REPred (item_5_5_7_total E) ∧
  ∀ S : Set ℕ, REPred (fun x => x ∈ S) → ∃ k, E k = S
abbrev VersalFamily := @item_5_5_7_versal

theorem item_5_5_8 {E : ℕ → Set ℕ} (h : item_5_5_7_versal E) :
    REPred (fun k => k ∈ E k) ∧ ¬item_5_4_13 (fun k => k ∈ E k) := by
  obtain ⟨total, allSets⟩ := h
  constructor
  · unfold REPred at total ⊢
    exact Partrec.comp total (Computable.pair Computable.id Computable.id)
  · intro dec
    obtain ⟨k,e⟩ := allSets {x | x ∉ E x} dec.2
    have bad : k ∈ E k ↔ k ∉ E k := Set.ext_iff.mp e k
    exact (fun a => (bad.mp a) a) (bad.mpr (fun a => bad.mp a a))
abbrev DiagonalUndecidability := @item_5_5_8

end Manin.ACourseInLogicForMathematicians.Chapter05
