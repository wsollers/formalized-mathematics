import Halmos.NaiveSetTheory.Section17.Basic
import Mathlib.Tactic.Linarith

/-! The dyadic counterexamples to well ordering. -/
namespace Halmos.NaiveSetTheory.Section17
open Section14

abbrev DyadicOrder : _root_.PartialOrder (ℕ × ℕ) := _root_.PartialOrder.lift DyadicFractionInterpretation (by
  intro p q he
  exact DyadicPairOrderIsPartial.antisymm p q ((DyadicComparisonBridge p q).mpr he.le)
    ((DyadicComparisonBridge q p).mpr he.ge))
attribute [local instance] DyadicOrder
abbrev DyadicLE : LE (ℕ × ℕ) := DyadicOrder.toLE
abbrev DyadicLT : LT (ℕ × ℕ) := DyadicOrder.toLT
abbrev DyadicPreorder : Preorder (ℕ × ℕ) := DyadicOrder.toPreorder
attribute [local instance] DyadicLE DyadicLT DyadicPreorder

theorem DyadicStrictBridge (p q : ℕ × ℕ) : p < q ↔
    (2 * p.1 + 1) * 2 ^ q.2 < (2 * q.1 + 1) * 2 ^ p.2 := by
  change DyadicFractionInterpretation p < DyadicFractionInterpretation q ↔ _
  unfold DyadicFractionInterpretation notation_P065L038
  rw [div_lt_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  norm_cast
theorem theorem_P074L016 :
    (∀ p : ℕ × ℕ, (p.1,p.2+1) < p) ∧
      (¬ ∃ a : ℕ × ℕ, IsLeast Set.univ a) ∧ ¬ WellOrderedSet (ℕ × ℕ) := by
  have hs (p : ℕ × ℕ) : (p.1,p.2+1) < p := by
    apply (DyadicStrictBridge _ _).mpr
    simp only [pow_succ]
    have hp : 0 < (2 : ℕ) ^ p.2 := pow_pos (by decide) _
    nlinarith
  have hn : ¬ ∃ a : ℕ × ℕ, IsLeast Set.univ a := by
    rintro ⟨a,ha⟩
    exact (not_lt_of_ge (ha.2 (Set.mem_univ (a.1,a.2+1)))) (hs a)
  refine ⟨hs,hn,fun h => ?_⟩
  exact hn (WellOrderedSetBridge.mp h Set.univ ⟨(0,0),Set.mem_univ _⟩)
abbrev DyadicPairOrderHasNoLeast := theorem_P074L016
abbrev definition_P074L019 : Set (ℕ × ℕ) := Set.Ici (1,1)
abbrev DyadicUpperRay := definition_P074L019
theorem theorem_P074L020 : IsLeast DyadicUpperRay (1,1) := ⟨by simp [DyadicUpperRay,definition_P074L019],fun _ h => h⟩
abbrev DyadicUpperRayLeast := theorem_P074L020

theorem DyadicUpperRayDescent (p : ℕ × ℕ) (hp : p ∈ DyadicUpperRay \ {(1,1)}) :
    ∃ q ∈ DyadicUpperRay \ {(1,1)}, q < p := by
  have hb : (1,1) < p := lt_of_le_of_ne hp.1 (fun he => hp.2 (Set.mem_singleton_iff.mpr he.symm))
  have hb' := (DyadicStrictBridge _ _).mp hb
  let q : ℕ × ℕ := (3 * 2 ^ p.2,p.2+2)
  have hq : (1,1) < q := by
    apply (DyadicStrictBridge _ _).mpr
    norm_num [q,pow_add]
    omega
  have hqp : q < p := by
    apply (DyadicStrictBridge _ _).mpr
    norm_num [q,pow_add] at hb' ⊢
    have hp2 : 0 < (2 : ℕ) ^ p.2 := pow_pos (by decide) _
    nlinarith
  exact ⟨q,⟨hq.le,fun he => hq.ne (Set.mem_singleton_iff.mp he).symm⟩,hqp⟩
set_option maxHeartbeats 800000 in
theorem theorem_P074L023 :
    (DyadicUpperRay \ {(1,1)}).Nonempty ∧
      (¬ ∃ a, IsLeast (DyadicUpperRay \ {(1,1)}) a) ∧ ¬ WellOrderedSet DyadicUpperRay := by
  have hpoint : (1,1) < (2,1) := (DyadicStrictBridge _ _).mpr (by norm_num)
  have hne : (DyadicUpperRay \ {(1,1)}).Nonempty :=
    ⟨(2,1),hpoint.le,fun he => hpoint.ne (Set.mem_singleton_iff.mp he).symm⟩
  have hn : ¬ ∃ a, IsLeast (DyadicUpperRay \ {(1,1)}) a := by
    rintro ⟨a,ha⟩
    obtain ⟨q,hq,hqa⟩ := DyadicUpperRayDescent a ha.1
    exact (not_lt_of_ge (ha.2 hq)) hqa
  refine ⟨hne,hn,fun hwo => ?_⟩
  obtain ⟨p,hp⟩ := hne
  have hwf : WellFounded ((· < ·) : DyadicUpperRay → DyadicUpperRay → Prop) := hwo.wf
  obtain ⟨a,ha,hmin⟩ := hwf.has_min {x : DyadicUpperRay | x.val ≠ (1,1)}
    ⟨⟨p,hp.1⟩,hp.2⟩
  obtain ⟨q,hq,hqa⟩ := DyadicUpperRayDescent a.val ⟨a.property,ha⟩
  exact hmin ⟨q,hq.1⟩ hq.2 hqa
abbrev DyadicUpperRayNotWellOrdered := theorem_P074L023

end Halmos.NaiveSetTheory.Section17
