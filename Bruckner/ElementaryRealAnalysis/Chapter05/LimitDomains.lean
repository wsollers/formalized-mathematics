import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exercises 5.1.5–12 and Notes 93–94. Domains are the real domains of the
expressions, not those of their totalized Lean extensions. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Real

private theorem derivedRightRay (a : ℝ) : derivedSet (Ici a) = Ici a := by
  rw [← closure_Ioi a]
  exact (perfect_iff_eq_derivedSet.mp isOpen_Ioi.perfect_closure).symm

private theorem derivedLeftRay (a : ℝ) : derivedSet (Iic a) = Iic a := by
  rw [← closure_Iio a]
  exact (perfect_iff_eq_derivedSet.mp isOpen_Iio.perfect_closure).symm

theorem note_93 (x : ℝ) : x ∈ derivedSet (Ici (0 : ℝ)) ↔ 0 ≤ x := by
  rw [derivedRightRay, mem_Ici]

abbrev SquareRootAccumulationCriterion := note_93

theorem exercise_5_1_5 :
    (-2 : ℝ) ∉ derivedSet (Ici (0 : ℝ)) ∧
      ∀ L : ℝ, Tendsto Real.sqrt (𝓝[Ici 0 \ {(-2 : ℝ)}] (-2)) (𝓝 L) := by
  have h : (-2 : ℝ) ∉ derivedSet (Ici (0 : ℝ)) := by
    rw [note_93]
    norm_num
  exact ⟨h, p286_l14 h Real.sqrt⟩

abbrev VacuousSquareRootLimitAtMinusTwo := exercise_5_1_5

theorem exercise_5_1_6 (x : ℝ) :
    x ∉ derivedSet {y : ℝ | 0 ≤ y ^ 2 - 2} ↔ x ∈ Ioo (-√2) (√2) := by
  have hD : {y : ℝ | 0 ≤ y ^ 2 - 2} = Iic (-√2) ∪ Ici (√2) := by
    ext y
    rw [mem_setOf_eq, sub_nonneg, ← not_lt, Real.sq_lt, not_and_or, not_lt, not_lt,
      mem_union, mem_Iic, mem_Ici]
  rw [hD, derivedSet_union, derivedLeftRay, derivedRightRay]
  simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le, mem_Ioo]

abbrev ExcludedCentersForRootOfSquareMinusTwo := exercise_5_1_6

/-- The argument of real arcsine must lie in the closed interval from −1 to 1. -/
theorem exercise_5_1_7 (x : ℝ) :
    x ∉ derivedSet {y : ℝ | |y + 2| ∈ Icc (-1 : ℝ) 1} ↔ x < -3 ∨ -1 < x := by
  have hD : {y : ℝ | |y + 2| ∈ Icc (-1 : ℝ) 1} = Icc (-3 : ℝ) (-1) := by
    ext y
    rw [mem_setOf_eq, mem_Icc, mem_Icc, abs_le]
    constructor
    · rintro ⟨_, hl, hu⟩
      constructor <;> linarith
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith [abs_nonneg (y + 2)], by linarith, by linarith⟩
  rw [hD, (Chapter04.example_4_6_2 (show (-3 : ℝ) < -1 by norm_num)).2]
  simp only [mem_Icc, not_and_or, not_le]

abbrev ExcludedCentersForArcsineOfAbsoluteShift := exercise_5_1_7

theorem exercise_5_1_8 {x : ℝ} (hx : x ∈ derivedSet (Ici (0 : ℝ))) :
    Tendsto Real.sqrt (𝓝[Ici 0 \ {x}] x) (𝓝 (√x)) := by
  apply (definition_5_1 hx Real.sqrt (√x)).mpr
  intro ε hε
  rcases ((note_93 x).mp hx).eq_or_lt with hzero | hpos
  · subst x
    refine ⟨ε ^ 2, pow_pos hε _, ?_⟩
    intro y hy _ hd
    rw [Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg y)]
    rw [sub_zero, abs_of_nonneg (mem_Ici.mp hy)] at hd
    exact (Real.sqrt_lt' hε).mpr hd
  · have hs := Real.sqrt_pos.mpr hpos
    refine ⟨ε * √x, mul_pos hε hs, ?_⟩
    intro y hy _ hd
    refine lt_of_mul_lt_mul_right ?_ hs.le
    calc
      |√y - √x| * √x ≤ |√y - √x| * (√y + √x) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg y)) (abs_nonneg _)
      _ = |y - x| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg y) hs.le), ← abs_mul,
          mul_comm, ← sq_sub_sq, Real.sq_sqrt (mem_Ici.mp hy), Real.sq_sqrt hpos.le]
      _ < ε * √x := hd

abbrev SquareRootLimitOnNonnegativeDomain := @exercise_5_1_8

private theorem zeroAccumulatesNonzero : (0 : ℝ) ∈ derivedSet {y : ℝ | y ≠ 0} := by
  apply (Chapter04.p244_l18 _ _).mpr
  intro c hc
  have h := (half_pos hc).ne'
  exact ⟨c / 2, ⟨⟨by linarith, by linarith⟩, h⟩, h⟩

/-- The same obstruction will serve on the part of `B` outside `A` in 5.1.12. -/
private theorem noReciprocalLimit {E : Set ℝ} {x : ℝ} (hx : x ∈ derivedSet E) (L : ℝ) :
    ¬ Tendsto (fun y => 1 / (y - x)) (𝓝[E \ {x}] x) (𝓝 L) := by
  intro h
  obtain ⟨δ, hδ, hlim⟩ := (definition_5_1 hx _ L).mp h 1 zero_lt_one
  have hL : 0 < |L| + 1 := by positivity
  obtain ⟨y, ⟨hy, hyE⟩, hn⟩ := (Chapter04.p244_l18 E x).mp hx
    (min δ (1 / (|L| + 1))) (lt_min hδ (one_div_pos.mpr hL))
  obtain ⟨hp, hd⟩ := (p286_l24 x y (min δ (1 / (|L| + 1)))).1.mpr ⟨hy, hn⟩
  obtain ⟨hdδ, hdL⟩ := lt_min_iff.mp hd
  have hb : |1 / (y - x)| < |L| + 1 := by
    calc
      _ = |1 / (y - x) - L + L| := by rw [sub_add_cancel]
      _ ≤ |1 / (y - x) - L| + |L| := abs_add_le _ _
      _ < |L| + 1 := by linarith [hlim y hyE hn hdδ]
  rw [abs_div, abs_one] at hb
  exact lt_asymm hdL ((one_div_lt hp hL).mp hb)

theorem exercise_5_1_9 :
    (0 : ℝ) ∈ derivedSet {y : ℝ | y ≠ 0} ∧
      ¬ ∃ L : ℝ, Tendsto (fun y => 1 / y) (𝓝[{y : ℝ | y ≠ 0} \ {0}] 0) (𝓝 L) := by
  refine ⟨zeroAccumulatesNonzero, ?_⟩
  rintro ⟨L, h⟩
  apply noReciprocalLimit zeroAccumulatesNonzero L
  simpa only [sub_zero] using h

abbrev NoFiniteReciprocalLimitAtZero := exercise_5_1_9

theorem exercise_5_1_10 :
    (0 : ℝ) ∈ derivedSet {y : ℝ | y ≠ 0} ∧
      ¬ ∃ L : ℝ, Tendsto (fun y => Real.sin (1 / y)) (𝓝[{y : ℝ | y ≠ 0} \ {0}] 0) (𝓝 L) := by
  refine ⟨zeroAccumulatesNonzero, ?_⟩
  rintro ⟨L, h⟩
  obtain ⟨δ, hδ, hlim⟩ := (definition_5_1 zeroAccumulatesNonzero _ L).mp h 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / δ) / (2 * π))
  let t : ℝ := π / 2 + n * (2 * π)
  have ht : 1 / δ < t := by
    have hmul := (div_lt_iff₀ (show 0 < 2 * π by positivity)).mp hn
    dsimp [t]
    linarith [Real.pi_pos]
  have ht0 := (one_div_pos.mpr hδ).trans ht
  have hp := one_div_pos.mpr ht0
  have hd := (one_div_lt ht0 hδ).mpr ht
  have hs : Real.sin t = 1 := by
    dsimp [t]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hpos := hlim (1 / t) hp.ne' hp.ne' (by rw [sub_zero, abs_of_pos hp]; exact hd)
  have hnz := neg_ne_zero.mpr hp.ne'
  have hneg := hlim (-(1 / t)) hnz hnz (by rw [sub_zero, abs_neg, abs_of_pos hp]; exact hd)
  rw [one_div_one_div, hs] at hpos
  rw [div_neg_eq_neg_div, one_div_one_div, Real.sin_neg, hs] at hneg
  linarith [(abs_lt.mp hpos).2, (abs_lt.mp hneg).1]

abbrev NoSineOfReciprocalLimitAtZero := exercise_5_1_10

theorem exercise_5_1_11 {E : Set ℝ} {x L : ℝ} {f : ℝ → ℝ} (hx : x ∈ derivedSet E)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => |f y|) (𝓝[E \ {x}] x) (𝓝 (|L|)) := by
  apply (definition_5_1 hx (fun y => |f y|) (|L|)).mpr
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := (definition_5_1 hx f L).mp hf ε hε
  exact ⟨δ, hδ, fun y hy hn hd =>
    (abs_abs_sub_abs_le_abs_sub (f y) L).trans_lt (hlim y hy hn hd)⟩

abbrev AbsoluteValueLimitByDefinition := @exercise_5_1_11

private theorem eventuallyOutside {B C : Set ℝ} {x : ℝ} (h : x ∉ derivedSet C) :
    ∀ᶠ y in 𝓝[B \ {x}] x, y ∉ C := by
  rw [mem_derivedSet, accPt_iff_frequently_nhdsNE, not_frequently] at h
  have hsub : 𝓝[B \ {x}] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ hy => hy.2
  exact h.filter_mono hsub

/-- Universal transfer of existence is equivalent to punctured local containment. -/
theorem exercise_5_1_12_a {A B : Set ℝ} {x : ℝ}
    (_hA : x ∈ derivedSet A) (_hB : x ∈ derivedSet B) :
    x ∉ derivedSet (B \ A) ↔
      ∀ f g : ℝ → ℝ, EqOn f g (A ∩ B) →
        (∃ L, Tendsto f (𝓝[A \ {x}] x) (𝓝 L)) →
          ∃ M, Tendsto g (𝓝[B \ {x}] x) (𝓝 M) := by
  classical
  constructor
  · rintro h f g hfg ⟨L, hf⟩
    have hAB : ∀ᶠ y in 𝓝[B \ {x}] x, y ∈ A ∩ B := by
      filter_upwards [self_mem_nhdsWithin, eventuallyOutside (B := B) h] with y hy hout
      exact ⟨by_contra fun hya => hout ⟨hy.1, hya⟩, hy.1⟩
    have hsub : 𝓝[B \ {x}] x ≤ 𝓝[A \ {x}] x := by
      apply nhdsWithin_le_of_mem
      filter_upwards [hAB, self_mem_nhdsWithin] with y hy hyB
      exact ⟨hy.1, hyB.2⟩
    exact ⟨L, (hf.mono_left hsub).congr' (hAB.mono fun _ hy => hfg hy)⟩
  · intro h hx
    let g : ℝ → ℝ := fun y => if y ∈ A then 0 else 1 / (y - x)
    have hfg : EqOn (fun _ => (0 : ℝ)) g (A ∩ B) := by
      intro y hy
      simp [g, hy.1]
    obtain ⟨L, hg⟩ := h (fun _ => 0) g hfg ⟨0, tendsto_const_nhds⟩
    have hsub : 𝓝[(B \ A) \ {x}] x ≤ 𝓝[B \ {x}] x :=
      nhdsWithin_mono x fun _ hy => ⟨hy.1.1, hy.2⟩
    apply noReciprocalLimit hx L
    apply (hg.mono_left hsub).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [g, if_neg hy.1.2]

abbrev LimitExistenceTransferIffLocalContainment := @exercise_5_1_12_a

/-- Without accumulation of the overlap, compatible functions can tend to 0 and 1. -/
theorem exercise_5_1_12_b {A B : Set ℝ} {x : ℝ}
    (_hA : x ∈ derivedSet A) (_hB : x ∈ derivedSet B) :
    x ∈ derivedSet (A ∩ B) ↔
      ∀ f g : ℝ → ℝ, EqOn f g (A ∩ B) → ∀ L M : ℝ,
        Tendsto f (𝓝[A \ {x}] x) (𝓝 L) → Tendsto g (𝓝[B \ {x}] x) (𝓝 M) → L = M := by
  classical
  constructor
  · intro hx f g hfg L M hf hg
    haveI := (p285_l11 _ _).mp hx
    have hA : 𝓝[(A ∩ B) \ {x}] x ≤ 𝓝[A \ {x}] x :=
      nhdsWithin_mono x fun _ hy => ⟨hy.1.1, hy.2⟩
    have hB : 𝓝[(A ∩ B) \ {x}] x ≤ 𝓝[B \ {x}] x :=
      nhdsWithin_mono x fun _ hy => ⟨hy.1.2, hy.2⟩
    apply tendsto_nhds_unique_of_eventuallyEq (hf.mono_left hA) (hg.mono_left hB)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hfg hy.1
  · intro h
    by_contra hx
    let g : ℝ → ℝ := fun y => if y ∈ A then 0 else 1
    have hfg : EqOn (fun _ => (0 : ℝ)) g (A ∩ B) := by
      intro y hy
      simp [g, hy.1]
    have hg : Tendsto g (𝓝[B \ {x}] x) (𝓝 1) := by
      have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[B \ {x}] x) (𝓝 1) := tendsto_const_nhds
      apply hc.congr'
      filter_upwards [self_mem_nhdsWithin, eventuallyOutside (B := B) hx] with y hy hout
      have hyA : y ∉ A := fun hya => hout ⟨hya, hy.1⟩
      simp only [g, if_neg hyA]
    exact zero_ne_one (h (fun _ => 0) g hfg 0 1 tendsto_const_nhds hg)

abbrev EqualLimitsIffOverlapAccumulates := @exercise_5_1_12_b

theorem note_94 {A B : Set ℝ} {x : ℝ} {f g : ℝ → ℝ}
    (hA : x ∈ derivedSet A) (hB : x ∈ derivedSet B) (hfg : EqOn f g (A ∩ B)) :
    (B ⊆ A → (∃ L, Tendsto f (𝓝[A \ {x}] x) (𝓝 L)) →
      ∃ M, Tendsto g (𝓝[B \ {x}] x) (𝓝 M)) ∧
    (x ∈ derivedSet (A ∩ B) → ∀ L M : ℝ, Tendsto f (𝓝[A \ {x}] x) (𝓝 L) →
      Tendsto g (𝓝[B \ {x}] x) (𝓝 M) → L = M) := by
  constructor
  · intro hsub
    have hn : x ∉ derivedSet (B \ A) := by
      intro hx
      obtain ⟨y, ⟨_, hy, hy'⟩, _⟩ := (Chapter04.p244_l18 _ _).mp hx 1 zero_lt_one
      exact hy' (hsub hy)
    exact (exercise_5_1_12_a hA hB).mp hn f g hfg
  · exact fun hx => (exercise_5_1_12_b hA hB).mp hx f g hfg

abbrev LimitRestrictionAndSharedAccumulation := @note_94

end Bruckner.ElementaryRealAnalysis.Chapter05
