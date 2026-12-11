import Kaplansky.SetTheoryAndMetricSpaces.Section3_2.Ordinals
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Order.Iterate
import Mathlib.Order.SuccPred.InitialSeg

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_2
open Set Function
open scoped Ordinal Cardinal InitialSeg
universe u

theorem ordinalCardinalMap :
    (∀ (α β : Type u) (r : α → α → Prop) (s : β → β → Prop),
      Nonempty (r ≃r s) → Cardinal.mk α = Cardinal.mk β) ∧
    Surjective (Ordinal.card : Ordinal.{u} → Cardinal.{u}) ∧
    ¬ Injective (Ordinal.card : Ordinal.{u} → Cardinal.{u}) := by
  refine ⟨fun α β r s ⟨e⟩ => Cardinal.mk_congr e.toEquiv, Cardinal.card_surjective, ?_⟩
  intro hi
  have he : Ordinal.card (ω + 1 : Ordinal.{u}) = Ordinal.card ω := by simp
  exact (ne_of_gt (lt_add_one (ω : Ordinal.{u}))) (hi he)
abbrev OrdinalCardinalMap := ordinalCardinalMap

theorem naturalOrdinals :
    typeLT (Fin 0) = 0 ∧
    (∀ n : ℕ, typeLT (Fin n) = n ∧ Ordinal.card (n : Ordinal.{u}) = n) ∧
    typeLT ℕ = ω ∧ (Cardinal.aleph0 : Cardinal.{u}).ord = ω := by
  exact ⟨Ordinal.type_fin 0, fun n => ⟨Ordinal.type_fin n, Ordinal.card_nat n⟩,
    Ordinal.type_nat_lt, Cardinal.ord_aleph0⟩
abbrev NaturalOrdinals := naturalOrdinals

theorem omegaSuccessor :
    Ordinal.type (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : PUnit.{1} → PUnit.{1} → Prop)) = ω + 1 ∧
    (ω : Ordinal.{u}) ≠ ω + 1 ∧
    Ordinal.card (ω + 1 : Ordinal.{u}) = Cardinal.aleph0 := by
  refine ⟨?_, ne_of_lt (lt_add_one _), ?_⟩
  · rw [Ordinal.type_sum_lex, Ordinal.type_nat_lt]
    simp
  · simp
abbrev OmegaSuccessor := omegaSuccessor

theorem alephEnumerationProperties :
    StrictMono (Cardinal.aleph : Ordinal.{u} → Cardinal.{u}) ∧
    range Cardinal.aleph = Ici Cardinal.aleph0 :=
  ⟨Cardinal.aleph.strictMono, Cardinal.range_aleph⟩
abbrev AlephEnumerationProperties := alephEnumerationProperties

theorem transfiniteInduction (P : Ordinal.{u} → Prop)
    (h : ∀ a, (∀ b < a, P b) → P a) : ∀ a, P a :=
  fun a => WellFoundedLT.induction a h
abbrev TransfiniteInduction := transfiniteInduction

theorem transfiniteConstruction (C : Ordinal.{u} → Sort v)
    (step : ∀ a, (∀ b, b < a → C b) → C a) :
    ∃ f : ∀ a, C a, ∀ a, f a = step a (fun b _ => f b) := by
  exact ⟨WellFoundedLT.fix step, fun a => WellFoundedLT.fix_eq step a⟩
abbrev TransfiniteConstruction := transfiniteConstruction

theorem countableOrdinalPowers :
    (∀ n : ℕ, 0 < n →
      Order.IsSuccLimit ((ω : Ordinal.{u}) ^ (n : Ordinal)) ∧
      Ordinal.card ((ω : Ordinal.{u}) ^ (n : Ordinal)) = Cardinal.aleph0) ∧
    (⨆ n : ℕ, (ω : Ordinal.{u}) ^ (n : Ordinal)) = ω ^ ω ∧
    Ordinal.card ((ω : Ordinal.{u}) ^ ω) = Cardinal.aleph0 := by
  refine ⟨fun n hn => ⟨Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (by simpa using Nat.ne_of_gt hn), ?_⟩,
    ?_, ?_⟩
  · rw [Ordinal.card_omega0_opow (by simpa using Nat.ne_of_gt hn), Ordinal.card_nat]
    exact max_eq_left Cardinal.natCast_le_aleph0
  · simpa using Ordinal.iSup_pow_natCast (o := (ω : Ordinal.{u})) Ordinal.omega0_pos
  · simp [Ordinal.card_omega0_opow, Ordinal.omega0_ne_zero]
abbrev CountableOrdinalPowers := countableOrdinalPowers

theorem epsilonZero :
    (Ordinal.epsilon 0 : Ordinal.{u}) = ⨆ n : ℕ, (fun a : Ordinal.{u} => ω ^ a)^[n] 0 ∧
    (Ordinal.epsilon 0 : Ordinal.{u}).card = Cardinal.aleph0 := by
  have he : (Ordinal.epsilon 0 : Ordinal.{u}) =
      ⨆ n : ℕ, (fun a : Ordinal.{u} => ω ^ a)^[n] 0 := by
    rw [Ordinal.epsilon_zero_eq_nfp, Ordinal.iSup_iterate_eq_nfp]
  refine ⟨he, le_antisymm ?_ ?_⟩
  · rw [he]
    apply Ordinal.card_iSup_le_lift (by simp)
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (Ordinal.card_opow_le _ _).trans (by simpa using ih)
  · simpa using Ordinal.card_le_card (Ordinal.omega0_lt_epsilon (0 : Ordinal.{u})).le
abbrev EpsilonZero := epsilonZero

theorem alternatingAlephOrd :
    StrictMono (fun n : ℕ => (fun o : Ordinal.{u} => (Cardinal.aleph o).ord)^[n] 0) ∧
    (Cardinal.aleph (0 : Ordinal.{u})).ord = ω ∧
    (Cardinal.aleph (ω : Ordinal.{u})).ord = Ordinal.omega ω := by
  refine ⟨?_, by simp, Cardinal.ord_aleph _⟩
  simpa only [Cardinal.ord_aleph] using
    Ordinal.omega.strictMono.strictMono_iterate_of_lt_map (by simp : (0 : Ordinal.{u}) < Ordinal.omega 0)
abbrev AlternatingAlephOrd := alternatingAlephOrd

theorem limitOrdinalExamples :
    (∀ b : Ordinal.{u}, Order.IsSuccLimit b ↔ ∃ c, 0 < c ∧ b = ω * c) ∧
    (∀ a : Ordinal.{u}, IsLeast {b | Order.IsSuccLimit b ∧ ω * a < b} (ω * (a + 1))) ∧
    (⨆ n : ℕ, (ω : Ordinal.{u}) * n) = ω ^ (2 : Ordinal) := by
  have hd : ∀ b : Ordinal.{u}, Order.IsSuccLimit b ↔ ∃ c, 0 < c ∧ b = ω * c := by
    intro b
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hb.isSuccPrelimit
      refine ⟨c, ?_, hc⟩
      by_contra hn
      have : c = 0 := le_zero_iff.mp (not_lt.mp hn)
      subst c
      simpa [hc] using hb.ne_bot
    · rintro ⟨c, hc, rfl⟩
      exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hc
  refine ⟨hd, ?_, ?_⟩
  · intro a
    refine ⟨⟨Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by positivity),
      (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (lt_add_one a)⟩, ?_⟩
    rintro b ⟨hb, hab⟩
    obtain ⟨c, hc, rfl⟩ := (hd b).mp hb
    apply (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
    have hlt : a < c := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.lt_iff_lt.mp hab
    exact Order.succ_le_iff.mpr hlt
  · rw [show (2 : Ordinal) = 1 + 1 by norm_num, Ordinal.opow_add_one, Ordinal.opow_one]
    exact Ordinal.apply_omega0_of_isNormal
      (Ordinal.isNormal_mul_right (a := (ω : Ordinal.{u})) Ordinal.omega0_pos)
abbrev LimitOrdinalExamples := limitOrdinalExamples

theorem limitCardinalExamples :
    (∀ a : Ordinal.{u}, IsLeast
      {c : Cardinal.{u} | Order.IsSuccLimit c ∧ Cardinal.preAleph (ω * a) < c}
      (Cardinal.preAleph (ω * (a + 1)))) ∧
    Cardinal.preAleph (ω : Ordinal.{u}) = Cardinal.aleph0 ∧
    Cardinal.preAleph ((ω : Ordinal.{u}) * 2) = Cardinal.aleph ω ∧
    Cardinal.preAleph ((ω : Ordinal.{u}) * 3) = Cardinal.aleph (ω * 2) := by
  have hm (a : Ordinal.{u}) : Order.IsSuccLimit (Cardinal.preAleph a) ↔ Order.IsSuccLimit a :=
    Cardinal.preAleph.toInitialSeg.isSuccLimit_apply_iff
  refine ⟨?_, Cardinal.preAleph_omega0, ?_, ?_⟩
  · intro a
    obtain ⟨hmem, hleast⟩ := limitOrdinalExamples.2.1 a
    refine ⟨⟨(hm _).mpr hmem.1, Cardinal.preAleph.strictMono hmem.2⟩, ?_⟩
    intro c hc
    obtain ⟨b, rfl⟩ := Cardinal.preAleph.surjective c
    exact Cardinal.preAleph.monotone (hleast ⟨(hm b).mp hc.1,
      Cardinal.preAleph.lt_iff_lt.mp hc.2⟩)
  · rw [Cardinal.aleph_eq_preAleph, Ordinal.mul_two]
  · rw [Cardinal.aleph_eq_preAleph]
    congr 1
    rw [show (3 : Ordinal) = 2 + 1 by norm_num, mul_add_one, Ordinal.mul_two]
    exact add_assoc _ _ _
abbrev LimitCardinalExamples := limitCardinalExamples

theorem firstUncountableProperties :
    (∀ o : Ordinal.{u}, o < Ordinal.omega 1 ↔ o.card ≤ Cardinal.aleph0) ∧
    (Ordinal.omega (1 : Ordinal.{u})).card = Cardinal.aleph 1 ∧
    Cardinal.mk {o : Ordinal.{u} // o.card = Cardinal.aleph0} =
      Cardinal.lift.{u + 1} (Cardinal.aleph (1 : Ordinal.{u})) := by
  have hh (o : Ordinal.{u}) : o < Ordinal.omega 1 ↔ o.card ≤ Cardinal.aleph0 := by
    rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff]
  refine ⟨hh, Ordinal.card_omega _, le_antisymm ?_ ?_⟩
  · let f : {o : Ordinal.{u} // o.card = Cardinal.aleph0} → Iio (Ordinal.omega 1) :=
      fun o => ⟨o.val, (hh o.val).mpr o.property.le⟩
    have hi : Injective f := fun a b h => Subtype.ext (congrArg (fun x : Iio (Ordinal.omega (1 : Ordinal.{u})) => x.val) h)
    simpa using Cardinal.mk_le_of_injective hi
  · let f : Iio (Ordinal.omega (1 : Ordinal.{u})) →
        {o : Ordinal.{u} // o.card = Cardinal.aleph0} := fun o =>
      ⟨ω + o.val, by
        rw [Ordinal.card_add, Ordinal.card_omega0]
        exact Cardinal.add_eq_left le_rfl ((hh o.val).mp o.property)⟩
    have hi : Injective f := by
      intro a b h
      apply Subtype.ext
      exact add_left_cancel (congrArg Subtype.val h)
    simpa using Cardinal.mk_le_of_injective hi
abbrev FirstUncountableProperties := firstUncountableProperties

end Kaplansky.SetTheoryAndMetricSpaces.Section3_2
