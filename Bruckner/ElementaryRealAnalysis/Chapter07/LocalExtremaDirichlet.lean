import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionDirichlet
import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaCountable
import Mathlib.Order.Interval.Set.Infinite

/-! §7.5, Exercises 4 and 5 (Dirichlet). The relative classification
includes both endpoints; only the open interval contributes local extrema
under the convention at the start of §7.5. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology
open Chapter04 (RationalPoints)
open Chapter05 (DirichletOnUnitInterval)

private theorem bothColors {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    (∃ y ∈ U, y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x ∧ 0 < DirichletOnUnitInterval y) ∧
    (∃ y ∈ U, y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x ∧ DirichletOnUnitInterval y = 0) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hi : ∃ c d : ℝ, c < d ∧ ∀ y ∈ Ioo c d, y ∈ U ∧ y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x := by
    rcases hx.2.eq_or_lt with rfl | h
    · refine ⟨max a 0, 1, max_lt ha zero_lt_one, ?_⟩
      rintro y ⟨hy, hy'⟩
      exact ⟨hs ⟨(max_lt_iff.mp hy).1, hy'.trans hb⟩, ⟨(max_lt_iff.mp hy).2, hy'⟩, hy'.ne⟩
    · refine ⟨x, min b 1, lt_min hb h, ?_⟩
      rintro y ⟨hy, hy'⟩
      exact ⟨hs ⟨ha.trans hy, (lt_min_iff.mp hy').1⟩,
        ⟨hx.1.trans_lt hy, (lt_min_iff.mp hy').2⟩, hy.ne'⟩
  obtain ⟨c, d, hcd, ht⟩ := hi
  obtain ⟨⟨y, hy, hq⟩, ⟨z, hz, hirr⟩⟩ := Chapter04.example_4_2_5.2 c d hcd
  obtain ⟨hyU, hyI, hyx⟩ := ht y hy
  obtain ⟨hzU, hzI, hzx⟩ := ht z hz
  exact ⟨⟨y, hyU, hyI, hyx, (Chapter05.p319_l20_corrected y).2.mpr ⟨hq, hyI.1.ne'⟩⟩,
    z, hzU, hzI, hzx, Chapter05.p319_l15.2.1 z hirr⟩

theorem exercise_7_5_4_relative {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (IsLocalMaxOn DirichletOnUnitInterval (Icc 0 1) x ↔ x ∈ RationalPoints ∧ x ≠ 0) ∧
    (IsLocalMinOn DirichletOnUnitInterval (Icc 0 1) x ↔ Irrational x ∨ x = 0) ∧
    ((∀ᶠ y in 𝓝[Icc 0 1 \ {x}] x, DirichletOnUnitInterval y < DirichletOnUnitInterval x) ↔
      x ∈ RationalPoints ∧ x ≠ 0) ∧
    ¬ (∀ᶠ y in 𝓝[Icc 0 1 \ {x}] x, DirichletOnUnitInterval x < DirichletOnUnitInterval y) := by
  obtain ⟨hn, hp⟩ := Chapter05.p319_l20_corrected x
  have hstrict (h : x ∈ RationalPoints ∧ x ≠ 0) :=
    (Chapter05.p319_l30 x hx).eventually (gt_mem_nhds (hp.mpr h))
  have hmax (h : ∀ᶠ y in 𝓝[Icc 0 1 \ {x}] x,
      DirichletOnUnitInterval y < DirichletOnUnitInterval x) :
      IsLocalMaxOn DirichletOnUnitInterval (Icc 0 1) x := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
    intro hyI
    rcases eq_or_ne y x with rfl | hne
    · exact le_rfl
    · exact (hy ⟨hyI, hne⟩).le
  have hpos (h : IsLocalMaxOn DirichletOnUnitInterval (Icc 0 1) x) :
      x ∈ RationalPoints ∧ x ≠ 0 := by
    obtain ⟨y, hy, hyI, _, hypos⟩ := (bothColors hx
      (show {t | t ∈ Icc (0 : ℝ) 1 → DirichletOnUnitInterval t ≤ DirichletOnUnitInterval x}
        ∈ 𝓝 x from eventually_nhdsWithin_iff.mp h)).1
    exact hp.mp (hypos.trans_le (hy (Ioo_subset_Icc_self hyI)))
  refine ⟨⟨hpos, fun h => hmax (hstrict h)⟩, ⟨?_, ?_⟩,
    ⟨fun h => hpos (hmax h), hstrict⟩, ?_⟩
  · intro h
    obtain ⟨z, hz, hzI, _, hz0⟩ := (bothColors hx
      (show {t | t ∈ Icc (0 : ℝ) 1 → DirichletOnUnitInterval x ≤ DirichletOnUnitInterval t}
        ∈ 𝓝 x from eventually_nhdsWithin_iff.mp h)).2
    by_cases hr : x ∈ RationalPoints
    · right
      by_contra hne
      exact (hp.mpr ⟨hr, hne⟩).not_ge ((hz (Ioo_subset_Icc_self hzI)).trans hz0.le)
    · exact .inl hr
  · intro h
    have hz : DirichletOnUnitInterval x = 0 := by
      rcases h with h | rfl
      · exact Chapter05.p319_l15.2.1 x h
      · exact Chapter05.p319_l15.1
    exact Eventually.of_forall fun y => hz.le.trans (Chapter05.p319_l20_corrected y).1
  · intro h
    obtain ⟨z, hz, hzI, hzx, hz0⟩ := (bothColors hx
      (show {t | t ∈ Icc (0 : ℝ) 1 \ {x} → DirichletOnUnitInterval x < DirichletOnUnitInterval t}
        ∈ 𝓝 x from eventually_nhdsWithin_iff.mp h)).2
    exact (hz ⟨Ioo_subset_Icc_self hzI, hzx⟩).not_ge (hz0.le.trans hn)

abbrev RelativeDirichletExtremaIncludingBothEndpoints := @exercise_7_5_4_relative

theorem exercise_7_5_4 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (IsLocalMax DirichletOnUnitInterval x ↔ x ∈ RationalPoints) ∧
    (IsLocalMin DirichletOnUnitInterval x ↔ Irrational x) ∧
    (StrictLocalMaximum DirichletOnUnitInterval x ↔ x ∈ RationalPoints) := by
  obtain ⟨hM, hm, hs, _⟩ := exercise_7_5_4_relative (Ioo_subset_Icc_self hx)
  have hI := Icc_mem_nhds hx.1 hx.2
  have he : 𝓝[Icc (0 : ℝ) 1 \ {x}] x = 𝓝[≠] x :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hI)
  rw [he] at hs
  have hx₀ : x ≠ 0 := hx.1.ne'
  simp only [hx₀, not_false_eq_true, and_true, or_false] at hm
  exact ⟨⟨fun h => (hM.mp (h.on _)).1, fun h => (hM.mpr ⟨h, hx₀⟩).isLocalMax hI⟩,
    ⟨fun h => hm.mp (h.on _), fun h => (hm.mpr h).isLocalMin hI⟩, ⟨fun h => (hs.mp h).1, fun h => hs.mpr ⟨h, hx₀⟩⟩⟩

abbrev DirichletPeaksAtRationalsAndValleysAtIrrationals := @exercise_7_5_4

theorem exercise_7_5_5_dirichlet :
    let M := {x ∈ Ioo (0 : ℝ) 1 | IsLocalMax DirichletOnUnitInterval x}
    M.Infinite ∧ (∀ x ∈ M, StrictLocalMaximum DirichletOnUnitInterval x) ∧
      {x ∈ Ioo (0 : ℝ) 1 | StrictLocalMaximum DirichletOnUnitInterval x}.Countable := by
  intro M
  refine ⟨?_, fun x h => (exercise_7_5_4 h.1).2.2.mpr ((exercise_7_5_4 h.1).1.mp h.2),
    (exercise_7_5_6 _).mono fun _ h => h.2⟩
  have hi : Function.Injective ((↑) : ℚ → ℝ) := Rat.cast_injective
  apply ((Ioo_infinite (zero_lt_one : (0 : ℚ) < 1)).image hi.injOn).mono
  rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
  have hm : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hq, by exact_mod_cast hq'⟩
  exact ⟨hm, (exercise_7_5_4 hm).1.mpr ⟨q, rfl⟩⟩

abbrev InfinitelyManyCountableStrictDirichletPeaks := exercise_7_5_5_dirichlet

end Bruckner.ElementaryRealAnalysis.Chapter07
