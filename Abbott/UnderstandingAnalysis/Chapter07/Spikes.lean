import Abbott.UnderstandingAnalysis.Chapter07.Limits
import Abbott.UnderstandingAnalysis.Chapter07.Criterion
import Abbott.UnderstandingAnalysis.Chapter04.Dirichlet

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Chapter04
theorem nullSupport {S : Set ℝ} (h : volume S = 0) (k : ∀ z ∉ S, f z = 0) (a b : ℝ) :
    (∫ z in a..b, f z) = 0 := by
  have t : f =ᵐ[volume] (fun _ => 0) := (ae_iff.mpr (by simpa using h) : ∀ᵐ z ∂volume, z ∉ S).mono k
  simpa using intervalIntegral.integral_congr_ae_restrict (ae_mono Measure.restrict_le_self t :
    f =ᵐ[volume.restrict (uIoc a b)] (fun _ => 0))
theorem sparseRI {S : Set ℝ} (hab : a < b) (h : IsClosed S) (k : volume S = 0)
    (r : GloballyBoundedOn f (Icc a b)) (v : ∀ z ∉ S, f z = 0) : RiemannIntegrable f a b := by
  apply (theorem_7_6_5 hab r).mpr
  apply measure_mono_null _ k
  intro z hz
  by_contra e
  exact hz.2 (continuousAt_const.congr (show (fun _ => (0:ℝ)) =ᶠ[𝓝 z] f from
    (h.isOpen_compl.eventually_mem e).mono fun y hy => (v y hy).symm)).continuousWithinAt
theorem zeroSmall (h : RiemannIntegrable f 0 1) (v : (∫ z in (0:ℝ)..1, f z) = 0)
    (e : 0 < ε) : ∃ n p, IntervalPartition 0 1 n p ∧ UpperSum f n p < ε := by
  obtain ⟨_,_,hp,k⟩ := (theorem_7_2_8 zero_lt_one (riemannFacts h).2.1).mp h ε e
  exact ⟨_,_,hp,by linarith [(sumBounds h hp).1]⟩
theorem popcornBounds (z : ℝ) : thomae z ∈ Icc (0:ℝ) 1 := by
  unfold thomae
  split
  · rename_i h
    have k : (1:ℝ) ≤ h.choose.den := by exact_mod_cast h.choose.den_pos
    exact ⟨by positivity, (div_le_one (by linarith)).mpr k⟩
  exact ⟨le_rfl,zero_le_one⟩
theorem popcornZero (z : ℝ) (h : Irrational z) : thomae z = 0 := dif_neg h

theorem theorem_P235L001 : HasRiemannIntegral thomae 0 1 0 := by
  have h : RiemannIntegrable thomae 0 1 := by
    apply corollary_8_19 zero_lt_one ⟨1,fun z _ => by rw [abs_of_nonneg (popcornBounds z).1]; exact (popcornBounds z).2⟩
    apply (countable_range ((↑) : ℚ → ℝ)).mono
    intro z hz
    by_contra e
    exact hz.2 ((theorem_P126L036 z).mpr e).continuousWithinAt
  exact (riemannIntegral_iff h).mpr (nullSupport ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)
    popcornZero 0 1).symm
abbrev PopcornIntegral := @theorem_P235L001

theorem exercise_7_3_2_a (hp : IntervalPartition 0 1 n p) : LowerSum thomae n p = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨z,hz,l,u⟩ := exists_irrational_btwn (hp.2.2.2 i (Finset.mem_range.mp hi))
  have k : IsLeast (thomae '' Icc (p i) (p (i+1))) 0 := by
    refine ⟨⟨z,⟨l.le,u.le⟩,popcornZero z hz⟩,?_⟩
    rintro _ ⟨y,_,rfl⟩; exact (popcornBounds y).1
  rw [k.csInf_eq,mul_zero]
abbrev PopcornLower := @exercise_7_3_2_a

theorem exercise_7_3_2_b (e : 0 < ε) : {z ∈ Icc (0:ℝ) 1 | ε/2 ≤ thomae z}.Finite := by
  let S := {z ∈ Icc (0:ℝ) 1 | ε/2 ≤ thomae z}
  by_contra q
  obtain ⟨z,_,hz⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).isCountablyCompact.exists_accPt_of_infinite
    (show S ⊆ Icc (0:ℝ) 1 from fun _ h => h.1) q
  have w := (exercise_4_2_3_c z).eventually (gt_mem_nhds (half_pos e))
  obtain ⟨y,hy,ky⟩ := (accPt_iff_frequently_nhdsNE.mp hz).and_eventually w |>.exists
  exact hy.2.not_gt ky
abbrev FinitePeaks := @exercise_7_3_2_b

theorem exercise_7_3_2_c (e : 0 < ε) : ∃ n p, IntervalPartition 0 1 n p ∧ UpperSum thomae n p < ε :=
  zeroSmall ⟨_,theorem_P235L001⟩ (theorem_8_17_value theorem_P235L001).2.symm e
abbrev PopcornUpper := @exercise_7_3_2_c

theorem exercise_7_6_1_a (hp : IntervalPartition 0 1 n p) : LowerSum thomae n p = 0 := exercise_7_3_2_a hp
abbrev PopcornLowerAgain := @exercise_7_6_1_a

theorem exercise_7_6_1_b (e : 0 < ε) : {z ∈ Icc (0:ℝ) 1 | ε/2 ≤ thomae z}.Finite := exercise_7_3_2_b e
abbrev PopcornPeaksAgain := @exercise_7_6_1_b

theorem exercise_7_6_1_c (e : 0 < ε) : ∃ n p, IntervalPartition 0 1 n p ∧ UpperSum thomae n p < ε := exercise_7_3_2_c e
abbrev PopcornUpperAgain := @exercise_7_6_1_c

theorem exercise_7_4_3_b : RiemannIntegrable thomae 0 1 ∧ (∀ x, 0 ≤ thomae x) ∧
    {x ∈ Icc (0:ℝ) 1 | 0 < thomae x}.Infinite ∧ (∫ x in (0:ℝ)..1, thomae x) = 0 := by
  refine ⟨⟨_,theorem_P235L001⟩,fun z => (popcornBounds z).1,?_,(theorem_8_17_value theorem_P235L001).2.symm⟩
  apply ((Set.Icc_infinite (by norm_num : (0:ℚ)<1)).image Rat.cast_injective.injOn).mono
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩,(theorem_P125L054 q).1⟩
abbrev InfinitelyOftenPositive := @exercise_7_4_3_b

end Abbott.UnderstandingAnalysis.Chapter07
