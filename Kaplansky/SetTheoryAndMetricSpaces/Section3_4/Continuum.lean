import Kaplansky.SetTheoryAndMetricSpaces.Section2_6.Exponentiation
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_4
open Cardinal Order
open scoped Ordinal Cardinal
universe u

/-- The type argument fixes the universe of cardinals. -/
def continuumHypothesis (_ : Type u) : Prop := Cardinal.continuum.{u} = Cardinal.aleph 1
abbrev ContinuumHypothesis := continuumHypothesis.{u}

/-- The type argument fixes the universe of cardinals. -/
def generalizedContinuumHypothesis (_ : Type u) : Prop :=
  ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal.{u}) ^ c = succ c
abbrev GeneralizedContinuumHypothesis := generalizedContinuumHypothesis.{u}

abbrev infiniteSum {ι : Type u} (f : ι → Cardinal.{u}) := Cardinal.sum f
abbrev InfiniteSum := @infiniteSum
abbrev infiniteProduct {ι : Type u} (f : ι → Cardinal.{u}) := Cardinal.prod f
abbrev InfiniteProduct := @infiniteProduct

theorem continuumLowerBound : Cardinal.aleph 1 ≤ Cardinal.continuum :=
  Cardinal.aleph_one_le_continuum
abbrev ContinuumLowerBound := continuumLowerBound

theorem gchAlephFormulation (α : Type u) : generalizedContinuumHypothesis α ↔
    ∀ o : Ordinal.{u}, (2 : Cardinal.{u}) ^ Cardinal.aleph o = Cardinal.aleph (o + 1) := by
  constructor
  · intro h o
    rw [h _ (aleph0_le_aleph o), succ_aleph]
  · intro h c hc
    obtain ⟨o, rfl⟩ := mem_range_aleph_iff.mpr hc
    rw [h, succ_aleph]
abbrev GchAlephFormulation := gchAlephFormulation

theorem gchNoIntermediate (α : Type u) : generalizedContinuumHypothesis α ↔
    ∀ c : Cardinal.{u}, ℵ₀ ≤ c → ¬ ∃ d, c < d ∧ d < 2 ^ c := by
  constructor
  · intro h c hc ⟨d, hd, hd'⟩
    exact (not_lt_of_ge (succ_le_of_lt hd)) (by simpa [h c hc] using hd')
  · intro h c hc
    apply le_antisymm
    · by_contra hn
      exact h c hc ⟨succ c, lt_succ c, lt_of_not_ge hn⟩
    · exact succ_le_of_lt (cantor c)
abbrev GchNoIntermediate := gchNoIntermediate

theorem exercise_1 {ι : Type u} (d e : ι → Cardinal.{u}) (h : ∀ i, d i < e i) :
    Cardinal.sum d < Cardinal.prod e := Cardinal.sum_lt_prod d e h
abbrev KoenigInequality := @exercise_1

theorem exercise_2 : Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) <
    Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) ^ ℵ₀ := by
  simpa only [ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0,
    Ordinal.cof_omega0] using lt_power_cof_ord (aleph0_le_aleph (Ordinal.omega0 : Ordinal.{u}))
abbrev AlephOmegaPowerStrict := exercise_2

theorem exercise_3 : Cardinal.continuum ≠ Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) := by
  intro h
  have hh := exercise_2.{u}
  rw [← h, Cardinal.continuum_power_aleph0] at hh
  exact lt_irrefl _ hh
abbrev ContinuumNotAlephOmega := exercise_3

theorem exercise_4 (α : Type u) (h : generalizedContinuumHypothesis α) (d e : Cardinal.{u})
    (hd : ℵ₀ ≤ d) (he : ℵ₀ ≤ e) (hde : 2 ^ e < d) (hl : ¬ IsSuccLimit d) : d ^ e = d := by
  have hn : ¬ IsSuccPrelimit d := fun hh => hl (Cardinal.isSuccLimit_iff.mpr ⟨ne_of_gt (aleph0_pos.trans_le hd), hh⟩)
  obtain ⟨a, _, ha⟩ := not_isSuccPrelimit_iff_succ_eq.mp hn
  have hea : e ≤ a := le_of_lt_succ (ha.symm ▸ (cantor e).trans hde)
  have haa : ℵ₀ ≤ a := he.trans hea
  have hd' : 2 ^ a = d := (h a haa).trans ha
  rw [← hd']
  exact Section2_6.exercise_6 a e haa he (hde.le.trans_eq hd'.symm)
abbrev SuccessorPowerUnderGch := exercise_4

theorem exercise_5 (α : Type u) (h : generalizedContinuumHypothesis α) :
    Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) ^ ℵ₀ =
      Cardinal.aleph (Ordinal.omega0 + 1 : Ordinal.{u}) := by
  let c := Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})
  have hc : ℵ₀ ≤ c := aleph0_le_aleph _
  have hu : c ^ ℵ₀ ≤ 2 ^ c := by
    calc
      c ^ ℵ₀ ≤ (2 ^ c) ^ ℵ₀ := power_le_power_right (cantor c).le
      _ = 2 ^ c := by rw [← power_mul, mul_eq_left hc hc aleph0_ne_zero]
  apply le_antisymm
  · exact hu.trans_eq ((h c hc).trans (succ_aleph _))
  · exact (succ_aleph _).symm ▸ succ_le_of_lt exercise_2
abbrev AlephOmegaPowerUnderGch := exercise_5
end Kaplansky.SetTheoryAndMetricSpaces.Section3_4
