import Halmos.NaiveSetTheory.Section25.CardinalOrder
import Mathlib.SetTheory.Cardinal.Ordinal

namespace Halmos.NaiveSetTheory.Section25
open Set Function
open scoped Cardinal Ordinal
universe u

theorem CountableOrdinalAdd {a b : Ordinal.{u}} (ha : a.card≤ℵ₀) (hb : b.card≤ℵ₀) : (a+b).card≤ℵ₀ := by
  rw [Ordinal.card_add]
  exact (add_le_add ha hb).trans_eq (Cardinal.add_eq_self le_rfl)

theorem CountableOrdinalMul {a b : Ordinal.{u}} (ha : a.card≤ℵ₀) (hb : b.card≤ℵ₀) : (a*b).card≤ℵ₀ := by
  rw [Ordinal.card_mul]
  exact (mul_le_mul' ha hb).trans_eq (Cardinal.mul_eq_self le_rfl)

theorem CountableOrdinalPower {a b : Ordinal.{u}} (ha : a.card≤ℵ₀) (hb : b.card≤ℵ₀) : (a^b).card≤ℵ₀ :=
  (Ordinal.card_opow_le a b).trans (max_le le_rfl (max_le ha hb))

theorem OmegaTowerCountable (n : ℕ) : (Section19.OmegaExponentTower n : Ordinal.{u}).card≤ℵ₀ := by
  induction n with
  | zero => simpa [Section19.OmegaExponentTower] using Cardinal.one_le_aleph0
  | succ n ih =>
    rw [Section19.EpsilonZeroPreviewBridge.2.1]
    exact CountableOrdinalPower (by simp) ih

theorem EpsilonZeroCountable : (Section19.EpsilonZeroPreview : Ordinal.{u}).card≤ℵ₀ := by
  rw [← Section19.EpsilonZeroPreviewBridge.2.2]
  apply Ordinal.card_iSup_le_lift (by simp)
  exact OmegaTowerCountable

theorem theorem_P109L036 (n k : ℕ) :
    ∀ a ∈ ([ω*n,ω*n+k,ω^(2 : Ordinal),ω^(2 : Ordinal)+k,ω^(2 : Ordinal)+ω*n,
      ω^(2 : Ordinal)*n,ω^(n : Ordinal),ω^(ω : Ordinal),Section19.OmegaExponentTower n,
      Section19.EpsilonZeroPreview,Section19.EpsilonZeroPreview+n,Section19.EpsilonZeroPreview+ω,
      Section19.EpsilonZeroPreview*2,Section19.EpsilonZeroPreview*ω,
      Section19.EpsilonZeroPreview*(ω^(ω : Ordinal)),
      Section19.EpsilonZeroPreview^Section19.EpsilonZeroPreview] : List Ordinal.{u}), a.card≤ℵ₀ := by
  have hw : (ω : Ordinal.{u}).card≤ℵ₀ := by simp
  have hn : (n : Ordinal.{u}).card≤ℵ₀ := by simp [Cardinal.natCast_le_aleph0]
  have hk : (k : Ordinal.{u}).card≤ℵ₀ := by simp [Cardinal.natCast_le_aleph0]
  have h2 : (2 : Ordinal.{u}).card≤ℵ₀ := by simp [Cardinal.natCast_le_aleph0]
  have hmul := CountableOrdinalMul hw hn
  have hsq := CountableOrdinalPower hw h2
  have hpow := CountableOrdinalPower hw hw
  have he := EpsilonZeroCountable.{u}
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨hmul,CountableOrdinalAdd hmul hk,hsq,CountableOrdinalAdd hsq hk,
    CountableOrdinalAdd hsq hmul,CountableOrdinalMul hsq hn,CountableOrdinalPower hw hn,hpow,
    OmegaTowerCountable n,he,CountableOrdinalAdd he hn,CountableOrdinalAdd he hw,
    CountableOrdinalMul he h2,CountableOrdinalMul he hw,CountableOrdinalMul he hpow,
    CountableOrdinalPower he he⟩
abbrev PreviouslyNamedOrdinalsCountable := theorem_P109L036

noncomputable abbrev definition_P109L038 : Ordinal.{u} := Ordinal.omega 1
noncomputable abbrev LeastUncountableOrdinal := definition_P109L038

theorem LeastUncountableOrdinalBridge (a : Ordinal.{u}) :
    a<LeastUncountableOrdinal ↔ a.card≤ℵ₀ :=
  (Cardinal.lt_omega_iff_card_lt).trans Cardinal.lt_aleph_one_iff

theorem theorem_P110L007 :
    Infinite ((ω : Ordinal.{u}).ToType) ∧
    IsWellOrder ((ω : Ordinal.{u}).ToType) (· < ·) ∧
    ∀ a : (ω : Ordinal.{u}).ToType, Finite (Iio a) := by
  refine ⟨Cardinal.infinite_iff.mpr (by simp),inferInstance,?_⟩
  intro a
  apply Cardinal.mk_lt_aleph0_iff.mp
  have ht := Ordinal.typein_lt_self a
  have hc := Ordinal.card_le_card ht.le
  rw [← Ordinal.card_type ((· < ·) : Iio a → Iio a → Prop),Ordinal.type_Iio_lt]
  exact Ordinal.card_lt_aleph0.mpr ht
abbrev OmegaInitialSegmentsFinite := theorem_P110L007

theorem theorem_P110L008 :
    Uncountable (LeastUncountableOrdinal : Ordinal.{u}).ToType ∧
    IsWellOrder (LeastUncountableOrdinal : Ordinal.{u}).ToType (· < ·) ∧
    ∀ a : (LeastUncountableOrdinal : Ordinal.{u}).ToType, Countable (Iio a) := by
  refine ⟨Cardinal.aleph0_lt_mk_iff.mp (by simp [LeastUncountableOrdinal,definition_P109L038]),inferInstance,?_⟩
  intro a
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [← Ordinal.card_type ((· < ·) : Iio a → Iio a → Prop),Ordinal.type_Iio_lt]
  exact (LeastUncountableOrdinalBridge _).mp (Ordinal.typein_lt_self a)
abbrev LeastUncountableOrdinalSegmentsCountable := theorem_P110L008

theorem theorem_P110L010 : CardinalNumber (LeastUncountableOrdinal : Ordinal.{u}) := Ordinal.isInitial_omega 1
abbrev LeastUncountableOrdinalIsCardinal := theorem_P110L010

noncomputable abbrev notation_P110L012 : Cardinal.{u} := Cardinal.aleph 1
noncomputable abbrev AlephOne := notation_P110L012

theorem theorem_P110L012O02 :
    (AlephOne : Cardinal.{u}) = Order.succ Cardinal.aleph0 ∧
    ∀ c : Cardinal.{u}, AlephOne≤c ↔ Cardinal.aleph0<c :=
  ⟨Cardinal.succ_aleph0.symm,fun _ => Cardinal.aleph_one_le_iff⟩
abbrev AlephOneSuccessorOfAlephZero := theorem_P110L012O02

theorem theorem_P110L017 : (AlephOne : Cardinal.{u}) ≤ 2^Cardinal.aleph0 :=
  Cardinal.aleph_one_le_iff.mpr (Cardinal.cantor _)
abbrev ContinuumAtLeastAlephOne := theorem_P110L017

def definition_P110L019 : Prop := (AlephOne : Cardinal.{0}) = 2^Cardinal.aleph0
abbrev ContinuumHypothesis := definition_P110L019

theorem ContinuumHypothesisBridge : ContinuumHypothesis ↔
    ¬ ∃ c : Cardinal.{0}, Cardinal.aleph0<c ∧ c<2^Cardinal.aleph0 := by
  constructor
  · intro he
    rintro ⟨c,hc,hd⟩
    have hle := Cardinal.aleph_one_le_iff.mpr hc
    change AlephOne≤c at hle
    rw [show AlephOne=2^Cardinal.aleph0 from he] at hle
    exact hd.not_ge hle
  · intro hn
    apply le_antisymm ContinuumAtLeastAlephOne
    apply le_of_not_gt
    intro h
    exact hn ⟨AlephOne,Cardinal.aleph0_lt_aleph_one,h⟩

end Halmos.NaiveSetTheory.Section25
