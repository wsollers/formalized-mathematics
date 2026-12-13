import Bruckner.ElementaryRealAnalysis.AppendixA.FunctionsDomains
import Bruckner.ElementaryRealAnalysis.Chapter01.Decimals
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmeticFat
import Bruckner.ElementaryRealAnalysis.Chapter06.NullCovers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! ## §6.8 — Missing digits and shorter Cantor deletions (PDF 414) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set MeasureTheory
open scoped ENNReal Pointwise

/-- Allow *any* expansion omitting seven, including an eventual tail of nines.
The floor-selected version is then a subset, with one represented by `0.999…`. -/
theorem exercise_6_8_12 :
    IsNullSet {x ∈ Icc (0 : ℝ) 1 | ∃ d : ℕ → Fin 10,
      Real.ofDigits d = x ∧ ∀ n, d n ≠ 7} ∧
    IsNullSet {x ∈ Icc (0 : ℝ) 1 | ∀ n, Real.digits x 10 n ≠ 7} := by
  let E := {x ∈ Icc (0 : ℝ) 1 | ∃ d : ℕ → Fin 10,
    Real.ofDigits d = x ∧ ∀ n, d n ≠ 7}
  let D := Finset.univ.erase (7 : Fin 10)
  let F (a : Fin 10) : Set ℝ :=
    (fun y : ℝ => (a.val : ℝ) * (10 : ℝ)⁻¹ + y) '' ((10 : ℝ)⁻¹ • E)
  have hcover : E ⊆ ⋃ a ∈ D, F a := by
    rintro _ ⟨_, d, rfl, hd⟩
    let t := fun n : ℕ => d (n + 1)
    have ht : Real.ofDigits t ∈ E :=
      ⟨(Chapter01.p027_l26 t).2, t, rfl, fun n => hd (n + 1)⟩
    refine mem_iUnion₂.mpr ⟨d 0, Finset.mem_erase.mpr ⟨hd 0, Finset.mem_univ _⟩,
      (10 : ℝ)⁻¹ * Real.ofDigits t, ⟨Real.ofDigits t, ht, rfl⟩, ?_⟩
    simpa [t, Real.ofDigitsTerm] using (Real.ofDigits_eq_sum_add_ofDigits d 1).symm
  have hvol (a : Fin 10) :
      volume (F a) = ENNReal.ofReal ((10 : ℝ)⁻¹) * volume E := by
    dsimp only [F]
    rw [image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume (by norm_num : 0 ≤ (10 : ℝ)⁻¹),
      Module.finrank_self, pow_one]
  have hzero : volume E = 0 := by
    by_contra hne
    have hfin : volume E ≠ ∞ := by
      apply ne_of_lt
      apply measure_lt_top_mono (show E ⊆ Icc (0 : ℝ) 1 from fun _ hx => hx.1)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hcard : D.card = 9 := by simp [D, Finset.card_erase_of_mem]
    have hq : ENNReal.ofReal (9 * (10 : ℝ)⁻¹) < 1 :=
      ENNReal.ofReal_lt_one.mpr (by norm_num)
    apply lt_irrefl (volume E)
    calc
      volume E ≤ volume (⋃ a ∈ D, F a) := measure_mono hcover
      _ ≤ ∑ a ∈ D, volume (F a) := measure_biUnion_finset_le D F
      _ = ENNReal.ofReal (9 * (10 : ℝ)⁻¹) * volume E := by
        simp_rw [hvol]
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
      _ < 1 * volume E := ENNReal.mul_lt_mul_left hne hfin hq
      _ = volume E := one_mul _
  refine ⟨(definition_6_30_iff E).mpr hzero,
    (definition_6_30_iff _).mpr (measure_mono_null ?_ hzero)⟩
  obtain ⟨_, hdec⟩ := AppendixA.p974_l18_corrected 7
  rintro x ⟨hx, hd⟩
  refine ⟨hx, ?_⟩
  rcases hx.2.eq_or_lt with h | h
  · exact ⟨fun _ => Fin.last 9, (Real.ofDigits_const_last_eq_one 9).trans h.symm,
      fun _ => (by decide : Fin.last 9 ≠ 7)⟩
  · exact ⟨Real.digits x 10, (hdec ⟨x, hx.1, h⟩).1, hd⟩

abbrev DecimalsOmittingSevenAreNull := exercise_6_8_12

/-- Use the half-length deletion sequence of §6.5.2, with index `n` for
interval number `n + 1`. The remaining half of the length rules out nullity. -/
theorem exercise_6_8_16 :
    ∃ (a b : ℕ → ℝ) (E : Set ℝ),
      (∀ n, a n < b n) ∧
      (∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      HasSum (fun n => b n - a n) (1 / 2) ∧ (∑' n, (b n - a n)) < 1 ∧
      (⋃ n, Ioo (a n) (b n)) ⊆ Ioo 0 1 ∧
      E = Icc 0 1 \ (⋃ n, Ioo (a n) (b n)) ∧ E ⊆ Icc 0 1 ∧
      IsClosed E ∧ IsNowhereDense E ∧ volume.real E = 1 / 2 ∧ ¬ IsNullSet E := by
  obtain ⟨a, b, hab, hd, hs, hG, hp, hn, _, _, hv⟩ := p390_l09
  let E := Icc (0 : ℝ) 1 \ (⋃ n, Ioo (a n) (b n))
  refine ⟨a, b, E, hab, hd, hs, ?_, hG, rfl, sdiff_subset, hp.2.closed, hn, hv, ?_⟩
  · rw [hs.tsum_eq]
    norm_num
  · intro hE
    have hz : volume.real E = 0 := by
      rw [Measure.real, (definition_6_30_iff E).mp hE, ENNReal.toReal_zero]
    have : (0 : ℝ) = 1 / 2 := hz.symm.trans hv
    norm_num at this

abbrev HalfLengthCantorDeletionsLeaveANonNullNowhereDenseSet := exercise_6_8_16

end Bruckner.ElementaryRealAnalysis.Chapter06
