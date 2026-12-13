import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences
import Mathlib.Analysis.Real.Sqrt

/-! §5.2.3. The arithmetic acts on total extensions, but each limit is taken
on the actual domain. In particular, ordinary division excludes zero divisors. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Real

variable {E F : Set ℝ} {x L M : ℝ} {f g : ℝ → ℝ}

theorem p304_l28 (f g : ℝ → ℝ) (y : ℝ) :
    (f + g) y = f y + g y ∧ (f - g) y = f y - g y ∧
      (f * g) y = f y * g y ∧ (g y ≠ 0 → (f / g) y * g y = f y) := by
  exact ⟨rfl, rfl, rfl, fun hg => div_mul_cancel₀ _ hg⟩

abbrev PointwiseArithmeticOfRealFunctions := p304_l28

theorem example_5_13 :
    (3 : ℝ) ∈ derivedSet (Set.univ : Set ℝ) ∧
      (∀ y : ℝ, 3 * y ^ 2 + 1 ≠ 0) ∧
      Tendsto (fun y : ℝ => (2 * y ^ 3 + 4) / (3 * y ^ 2 + 1)) (𝓝[≠] 3) (𝓝 (29 / 14)) := by
  have hd (y : ℝ) : 3 * y ^ 2 + 1 ≠ 0 := by positivity
  refine ⟨by rw [Chapter04.example_4_6_4]; exact mem_univ _, hd, ?_⟩
  have h : Tendsto (fun y : ℝ => y) (𝓝[≠] 3) (𝓝 3) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [show (29 : ℝ) / 14 = (2 * 3 ^ 3 + 4) / (3 * 3 ^ 2 + 1) by norm_num]
  exact (((h.pow 3).const_mul 2).add_const 4).div
    (((h.pow 2).const_mul 3).add_const 1) (hd 3)

abbrev CubicOverQuadraticLimitAtThree := example_5_13

theorem example_5_14 :
    (0 : ℝ) ∈ derivedSet (Ici 0) ∧ (0 : ℝ) ∈ derivedSet (Iic 0) ∧
      Tendsto Real.sqrt (𝓝[Ici 0 \ {0}] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ => √(-y)) (𝓝[Iic 0 \ {0}] 0) (𝓝 0) ∧
      (Ici (0 : ℝ) ∩ Iic 0) = {0} ∧ (0 : ℝ) ∉ derivedSet (Ici 0 ∩ Iic 0) := by
  have h (S : Set ℝ) : Tendsto (fun y : ℝ => y) (𝓝[S] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : (Ici (0 : ℝ) ∩ Iic 0) = {0} := by rw [Ici_inter_Iic, Icc_self]
  refine ⟨?_, ?_, ?_, ?_, he, ?_⟩
  · rw [p285_l11, Ici_sdiff_left]
    infer_instance
  · rw [p285_l11, Iic_sdiff_right]
    infer_instance
  · simpa only [Real.sqrt_zero] using (h (Ici 0 \ {0})).sqrt
  · simpa only [neg_zero, Real.sqrt_zero] using (h (Iic 0 \ {0})).neg.sqrt
  · rw [he]
    intro hacc
    obtain ⟨u, hu, hn, _⟩ := (p292_l04 _ _).mp hacc
    exact hn 0 (mem_singleton_iff.mp (hu 0))

abbrev OppositeSquareRootsLoseTheirCommonDomain := example_5_14

theorem p305_l37 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    x ∈ derivedSet E ∧ x ∈ derivedSet F ∧
      Tendsto f (𝓝[(E ∩ F) \ {x}] x) (𝓝 L) ∧
      Tendsto g (𝓝[(E ∩ F) \ {x}] x) (𝓝 M) := by
  exact ⟨derivedSet_mono _ _ inter_subset_left hx, derivedSet_mono _ _ inter_subset_right hx,
    hf.mono_left (nhdsWithin_mono _ fun _ hy => ⟨hy.1.1, hy.2⟩),
    hg.mono_left (nhdsWithin_mono _ fun _ hy => ⟨hy.1.2, hy.2⟩)⟩

abbrev RestrictLimitsToAnAccumulatingIntersection := @p305_l37

theorem theorem_5_15 (hx : x ∈ derivedSet E)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (C : ℝ) :
    Tendsto (fun y => C * f y) (𝓝[E \ {x}] x) (𝓝 (C * L)) := by
  exact hf.const_mul C

abbrev LimitOfScalarMultiple := @theorem_5_15

theorem theorem_5_16 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => f y + g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L + M)) ∧
      Tendsto (fun y => f y - g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L - M)) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  exact ⟨hf'.add hg', hf'.sub hg'⟩

abbrev SumAndDifferenceLimitsOnCommonDomain := @theorem_5_16

theorem theorem_5_17 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => f y * g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L * M)) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  exact hf'.mul hg'

abbrev ProductLimitOnCommonDomain := @theorem_5_17

/-! Exercise 5.2.8. Project the graph onto the input coordinate. For the
quotient a result must solve the multiplication equation uniquely, and for
a square root it must be a nonnegative real square root. -/

theorem exercise_5_2_8_a (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | ∃ z : ℝ, y ∈ E ∧ y ∈ F ∧ z = f y + g y} = E ∩ F := by
  ext y
  exact ⟨fun ⟨_, he, hf, _⟩ => ⟨he, hf⟩, fun hy => ⟨f y + g y, hy.1, hy.2, rfl⟩⟩

abbrev DomainOfSum := exercise_5_2_8_a

theorem exercise_5_2_8_b (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | ∃ z : ℝ, y ∈ E ∧ y ∈ F ∧ z = f y - g y} = E ∩ F := by
  ext y
  exact ⟨fun ⟨_, he, hf, _⟩ => ⟨he, hf⟩, fun hy => ⟨f y - g y, hy.1, hy.2, rfl⟩⟩

abbrev DomainOfDifference := exercise_5_2_8_b

theorem exercise_5_2_8_c (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | ∃ z : ℝ, y ∈ E ∧ y ∈ F ∧ z = f y * g y} = E ∩ F := by
  ext y
  exact ⟨fun ⟨_, he, hf, _⟩ => ⟨he, hf⟩, fun hy => ⟨f y * g y, hy.1, hy.2, rfl⟩⟩

abbrev DomainOfProduct := exercise_5_2_8_c

theorem exercise_5_2_8_d (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | y ∈ E ∩ F ∧ ∃! z : ℝ, z * g y = f y} = (E ∩ F) ∩ {y | g y ≠ 0} := by
  ext y
  constructor
  · rintro ⟨hy, z, hz, hu⟩
    refine ⟨hy, fun hzero => ?_⟩
    have h : z + 1 = z := hu (z + 1) (by dsimp only; rw [← hz, hzero, mul_zero, mul_zero])
    linarith
  · rintro ⟨hy, hn⟩
    exact ⟨hy, f y / g y, div_mul_cancel₀ _ hn, fun _ hz => (eq_div_iff hn).mpr hz⟩

abbrev DomainOfOrdinaryQuotient := exercise_5_2_8_d

theorem exercise_5_2_8_e (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | ∃ t z : ℝ, y ∈ F ∧ t = g y ∧ t ∈ E ∧ z = f t} = F ∩ g ⁻¹' E := by
  ext y
  constructor
  · rintro ⟨t, z, hy, rfl, ht, _⟩
    exact ⟨hy, ht⟩
  · rintro ⟨hy, ht⟩
    exact ⟨g y, f (g y), hy, rfl, ht, rfl⟩

abbrev DomainOfComposition := exercise_5_2_8_e

private theorem realRootDomain (D : Set ℝ) (h : ℝ → ℝ) :
    {y | y ∈ D ∧ ∃ z : ℝ, 0 ≤ z ∧ z ^ 2 = h y} = D ∩ {y | 0 ≤ h y} := by
  ext y
  constructor
  · rintro ⟨hy, z, _, hz⟩
    exact ⟨hy, (sq_nonneg z).trans hz.le⟩
  · rintro ⟨hy, hn⟩
    exact ⟨hy, √(h y), Real.sqrt_nonneg _, Real.sq_sqrt hn⟩

theorem exercise_5_2_8_f (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | y ∈ E ∩ F ∧ ∃ z : ℝ, 0 ≤ z ∧ z ^ 2 = f y + g y} =
      (E ∩ F) ∩ {y | 0 ≤ f y + g y} := by
  exact realRootDomain (E ∩ F) (fun y => f y + g y)

abbrev DomainOfSquareRootOfSum := exercise_5_2_8_f

theorem exercise_5_2_8_g (E F : Set ℝ) (f g : ℝ → ℝ) :
    {y | y ∈ E ∩ F ∧ ∃ z : ℝ, 0 ≤ z ∧ z ^ 2 = f y * g y} =
      (E ∩ F) ∩ {y | 0 ≤ f y * g y} := by
  exact realRootDomain (E ∩ F) (fun y => f y * g y)

abbrev DomainOfSquareRootOfProduct := exercise_5_2_8_g

theorem note_105 (hx : x ∈ derivedSet (E ∩ F))
    (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) (hM : M ≠ 0) :
    x ∈ derivedSet ((E ∩ F) ∩ {y | g y ≠ 0}) ∧
      𝓝[((E ∩ F) ∩ {y | g y ≠ 0}) \ {x}] x = 𝓝[(E ∩ F) \ {x}] x := by
  have hsub : 𝓝[(E ∩ F) \ {x}] x ≤ 𝓝[F \ {x}] x :=
    nhdsWithin_mono x fun _ hy => ⟨hy.1.2, hy.2⟩
  have hn : {y | g y ≠ 0} ∈ 𝓝[(E ∩ F) \ {x}] x :=
    (hg.eventually_ne hM).filter_mono hsub
  have he : 𝓝[((E ∩ F) ∩ {y | g y ≠ 0}) \ {x}] x = 𝓝[(E ∩ F) \ {x}] x := by
    rw [inter_sdiff_right_comm, nhdsWithin_inter_of_mem' hn]
  refine ⟨?_, he⟩
  rw [p285_l11, he]
  exact (p285_l11 _ _).mp hx

abbrev NonzeroLimitPreservesQuotientDomainAccumulation := @note_105

theorem theorem_5_18 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M))
    (hM : M ≠ 0) :
    x ∈ derivedSet ((E ∩ F) ∩ {y | g y ≠ 0}) ∧
      Tendsto (fun y => f y / g y) (𝓝[((E ∩ F) ∩ {y | g y ≠ 0}) \ {x}] x) (𝓝 (L / M)) := by
  obtain ⟨ha, he⟩ := note_105 hx hg hM
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  refine ⟨ha, ?_⟩
  rw [he]
  exact hf'.div hg' hM

abbrev LimitOnTheOrdinaryQuotientDomain := @theorem_5_18

theorem note_104 (hx : x ∉ derivedSet (E ∩ F)) (f g : ℝ → ℝ) :
    (∀ L : ℝ, Tendsto (fun y => f y + g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 L)) ∧
      ¬ ∃ L : ℝ, x ∈ derivedSet (E ∩ F) ∧
        Tendsto (fun y => f y + g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 L) := by
  exact ⟨p286_l14 hx (fun y => f y + g y), fun ⟨_, ha, _⟩ => hx ha⟩

abbrev VacuityIsNotAnOrdinarySumLimit := @note_104

theorem exercise_5_2_9 :
    ∃ (E F : Set ℝ) (f g : ℝ → ℝ), (0 : ℝ) ∈ derivedSet E ∧ (0 : ℝ) ∈ derivedSet F ∧
      Tendsto f (𝓝[E \ {0}] 0) (𝓝 0) ∧ Tendsto g (𝓝[F \ {0}] 0) (𝓝 0) ∧
      (0 : ℝ) ∉ derivedSet (E ∩ F) ∧
      ∀ L : ℝ, Tendsto (fun y => f y + g y) (𝓝[(E ∩ F) \ {0}] 0) (𝓝 L) := by
  obtain ⟨ha, hb, hf, hg, _, hn⟩ := example_5_14
  exact ⟨Ici 0, Iic 0, Real.sqrt, fun y => √(-y), ha, hb, hf, hg, hn,
    (note_104 hn Real.sqrt (fun y => √(-y))).1⟩

abbrev SeparateLimitsDoNotGuaranteeACommonApproach := exercise_5_2_9

theorem exercise_5_2_10 :
    ∃ f g : ℝ → ℝ, (0 : ℝ) ∈ derivedSet ({0}ᶜ : Set ℝ) ∧
      (¬ ∃ L : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 L)) ∧
      (¬ ∃ M : ℝ, Tendsto g (𝓝[≠] 0) (𝓝 M)) ∧
      Tendsto (fun y => f y + g y) (𝓝[≠] 0) (𝓝 0) := by
  let s (y : ℝ) := |y| / y
  refine ⟨s, fun y => -s y, ?_, exercise_5_1_16, ?_, ?_⟩
  · rw [p285_l11, sdiff_singleton_eq_self (by simp : (0 : ℝ) ∉ ({0}ᶜ : Set ℝ))]
    infer_instance
  · rintro ⟨M, h⟩
    exact exercise_5_1_16 ⟨-M, h.neg.congr fun y => neg_neg (s y)⟩
  · simp only [add_neg_cancel]
    exact tendsto_const_nhds

abbrev OppositeJumpsCancelInTheSum := exercise_5_2_10

theorem exercise_5_2_11 (hx : x ∈ derivedSet (E ∩ F))
    (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) (hM : M ≠ 0) :
    (∀ᶠ y in 𝓝[F \ {x}] x, g y ≠ 0) ∧ x ∈ derivedSet ((E ∩ F) ∩ {y | g y ≠ 0}) := by
  exact ⟨hg.eventually_ne hM, (note_105 hx hg hM).1⟩

abbrev NoGlobalNonvanishingHypothesisNeeded := @exercise_5_2_11

end Bruckner.ElementaryRealAnalysis.Chapter05
