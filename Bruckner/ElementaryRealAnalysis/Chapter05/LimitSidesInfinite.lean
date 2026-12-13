import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSides
import Bruckner.ElementaryRealAnalysis.Chapter02.Divergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §5.1.5. Neither infinite direction is a real number. At an infinite
argument the domain must meet every corresponding tail of the line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter LimitSides
open scoped Topology

variable {E : Set ℝ} {x : ℝ}

theorem p299_l06 :
    (∃ u : ℕ → ℝ, (¬ ∃ L, Tendsto u atTop (𝓝 L)) ∧
      ¬ Tendsto u atTop atTop ∧ ¬ Tendsto u atTop atBot) ∧
    (∃ u : ℕ → ℝ, Tendsto u atTop atTop) ∧ (∃ u : ℕ → ℝ, Tendsto u atTop atBot) := by
  refine ⟨⟨_, Chapter02.exercise_2_4_10, Chapter02.p071_l20, ?_⟩,
    ⟨_, Chapter02.exercise_2_5_2⟩, ⟨_, Chapter02.exercise_2_5_4 _ Chapter02.exercise_2_5_2⟩⟩
  intro h
  obtain ⟨n, hn⟩ := (tendsto_atBot.mp h (-2)).exists
  change (-1 : ℝ) ^ (n + 1) ≤ -2 at hn
  rcases neg_one_pow_eq_or ℝ (n + 1) with he | he <;> linarith

abbrev MereDivergenceAndBothInfiniteDirections := p299_l06

theorem p299_l21 {F : Filter ℝ} (hne : F.NeBot) {f : ℝ → ℝ}
    (h : Tendsto f F atTop ∨ Tendsto f F atBot) : ¬ ∃ L : ℝ, Tendsto f F (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact h.elim (fun ht => not_tendsto_nhds_of_tendsto_atTop ht L hL)
    (fun hb => not_tendsto_nhds_of_tendsto_atBot hb L hL)

abbrev InfiniteFunctionLimitExcludesEveryRealLimit := @p299_l21

theorem p298_l28 :
    Tendsto (fun y : ℝ => 1 / y) (𝓝[>] 0) atTop ∧
      Tendsto (fun y : ℝ => 1 / y) (𝓝[<] 0) atBot ∧
      (¬ ∃ L : ℝ, Tendsto (fun y : ℝ => 1 / y) (𝓝[>] 0) (𝓝 L)) ∧
      (¬ ∃ L : ℝ, Tendsto (fun y : ℝ => 1 / y) (𝓝[<] 0) (𝓝 L)) := by
  have hr : Tendsto (fun y : ℝ => 1 / y) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun y : ℝ => 1 / y) (𝓝[<] 0) atBot := by
    simp only [one_div]
    exact tendsto_inv_nhdsLT_zero
  exact ⟨hr, hl, p299_l21 inferInstance (.inl hr), p299_l21 inferInstance (.inr hl)⟩

abbrev ReciprocalHasOppositeInfiniteSides := p298_l28

private theorem top_thresholds {F : Filter ℝ} {f : ℝ → ℝ} :
    Tendsto f F atTop ↔ ∀ M : ℝ, 0 < M → ∀ᶠ y in F, M ≤ f y := by
  rw [tendsto_atTop]
  refine ⟨fun h M _ => h M, fun h M => ?_⟩
  exact (h (max M 1) (zero_lt_one.trans_le (le_max_right _ _))).mono
    fun _ hy => (le_max_left _ _).trans hy

private theorem bot_thresholds {F : Filter ℝ} {f : ℝ → ℝ} :
    Tendsto f F atBot ↔ ∀ m : ℝ, m < 0 → ∀ᶠ y in F, f y ≤ m := by
  rw [tendsto_atBot]
  refine ⟨fun h m _ => h m, fun h m => ?_⟩
  exact (h (min m (-1)) ((min_le_right _ _).trans_lt (by norm_num))).mono
    fun _ hy => hy.trans (min_le_left _ _)

theorem definition_5_9 (hx : (𝓝[E ∩ Ioi x] x).NeBot) (f : ℝ → ℝ) :
    Tendsto f (𝓝[E ∩ Ioi x] x) atTop ↔
      ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, x < y → y < x + δ → M ≤ f y := by
  simp only [top_thresholds, eventually_right]

abbrev PositiveInfiniteRightLimit := @definition_5_9

theorem p299_l15 (hx : (𝓝[E ∩ Ioi x] x).NeBot) (f : ℝ → ℝ) :
    Tendsto f (𝓝[E ∩ Ioi x] x) atBot ↔
      ∀ m : ℝ, m < 0 → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, x < y → y < x + δ → f y ≤ m := by
  simp only [bot_thresholds, eventually_right]

abbrev NegativeInfiniteRightLimit := @p299_l15

theorem exercise_5_1_32_definition (hx : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) :
    Tendsto f (𝓝[E ∩ Iio x] x) atTop ↔
      ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, x - δ < y → y < x → M ≤ f y := by
  simp only [top_thresholds, eventually_left]

abbrev PositiveInfiniteLeftLimit := @exercise_5_1_32_definition

theorem p299_l19 (hx : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) :
    Tendsto f (𝓝[E ∩ Iio x] x) atBot ↔
      ∀ m : ℝ, m < 0 → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, x - δ < y → y < x → f y ≤ m := by
  simp only [bot_thresholds, eventually_left]

abbrev NegativeInfiniteLeftLimit := @p299_l19

theorem p299_l20 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    (Tendsto f (𝓝[E \ {x}] x) atTop ↔
      ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, y ≠ x → |y - x| < δ → M ≤ f y) ∧
    (Tendsto f (𝓝[E \ {x}] x) atBot ↔
      ∀ m : ℝ, m < 0 → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, y ≠ x → |y - x| < δ → f y ≤ m) := by
  constructor <;>
    simp only [top_thresholds, bot_thresholds, eventually_near, Set.mem_sdiff, mem_singleton_iff,
      and_imp]

abbrev BothInfiniteLimitsOnAPuncturedDomain := @p299_l20

/-- Specialize the target `G` to `atTop` or `atBot`. -/
theorem exercise_5_1_31 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (G : Filter ℝ) :
    Tendsto f (𝓝[E \ {x}] x) G ↔
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ E) → (∀ n, u n ≠ x) →
        Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop G := by
  constructor
  · intro h u hu hn ht
    exact h.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun n => ⟨hu n, hn n⟩⟩)
  · intro h
    apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    by_contra hn
    obtain ⟨u, ht, hu⟩ := exists_seq_forall_of_frequently
      (frequently_nhdsWithin_iff.mp (not_eventually.mp hn))
    obtain ⟨n, hn'⟩ := ((h u (fun n => (hu n).2.1) (fun n => (hu n).2.2) ht).eventually_mem hS).exists
    exact (hu n).1 hn'

abbrev SequentialCriterionIncludingInfiniteLimits := @exercise_5_1_31

theorem exercise_5_1_31_right (hx : (𝓝[E ∩ Ioi x] x).NeBot) (f : ℝ → ℝ) (G : Filter ℝ) :
    Tendsto f (𝓝[E ∩ Ioi x] x) G ↔
      ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, u n ∈ E) → (∀ n, x < u n) →
        Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop G := by
  constructor
  · intro h u _ hu hn ht
    exact h.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun n => ⟨hu n, hn n⟩⟩)
  · intro h
    apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    rw [eventually_right, right_test]
    exact fun u ha hu hn ht => (h u ha hu hn ht).eventually_mem hS

abbrev RightSequentialCriterionIncludingInfiniteLimits := @exercise_5_1_31_right

theorem exercise_5_1_31_left (hx : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) (G : Filter ℝ) :
    Tendsto f (𝓝[E ∩ Iio x] x) G ↔
      ∀ u : ℕ → ℝ, StrictMono u → (∀ n, u n ∈ E) → (∀ n, u n < x) →
        Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop G := by
  constructor
  · intro h u _ hu hn ht
    exact h.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun n => ⟨hu n, hn n⟩⟩)
  · intro h
    apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    rw [eventually_left, left_test]
    exact fun u ha hu hn ht => (h u ha hu hn ht).eventually_mem hS

abbrev LeftSequentialCriterionIncludingInfiniteLimits := @exercise_5_1_31_left

theorem exercise_5_1_32 (hx : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) :
    (𝓝[{y | -y ∈ E} ∩ Ioi (-x)] (-x)).NeBot ∧
      (Tendsto f (𝓝[E ∩ Iio x] x) atTop ↔
        Tendsto (fun y => f (-y)) (𝓝[{y | -y ∈ E} ∩ Ioi (-x)] (-x)) atTop) := by
  have hneg : Tendsto (fun y : ℝ => -y) (𝓝[E ∩ Iio x] x)
      (𝓝[{y | -y ∈ E} ∩ Ioi (-x)] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall ?_⟩
    intro y hy
    exact ⟨show - -y ∈ E by simpa using hy.1, neg_lt_neg (mem_Iio.mp hy.2)⟩
  refine ⟨hneg.neBot, ?_⟩
  rw [exercise_5_1_32_definition hx, definition_5_9 hneg.neBot]
  constructor
  · intro h M hM
    obtain ⟨δ, hδ, hd⟩ := h M hM
    exact ⟨δ, hδ, fun y hy h₁ h₂ => hd (-y) hy (by linarith) (by linarith)⟩
  · intro h M hM
    obtain ⟨δ, hδ, hd⟩ := h M hM
    refine ⟨δ, hδ, fun y hy h₁ h₂ => ?_⟩
    simpa only [neg_neg] using hd (-y) (show - -y ∈ E by simpa using hy)
      (by linarith) (by linarith)

abbrev ReflectPositiveInfiniteLeftLimitToTheRight := @exercise_5_1_32

private theorem square_radius (x ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → |y ^ 2 - x ^ 2| < ε := by
  have hc : 0 < 1 + 2 * |x| := by positivity
  refine ⟨min 1 (ε / (1 + 2 * |x|)), lt_min zero_lt_one (div_pos hε hc), ?_⟩
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp hy
  have hsum : |y + x| ≤ 1 + 2 * |x| := by
    rw [show y + x = y - x + (x + x) by ring]
    linarith [abs_add_le (y - x) (x + x), abs_add_le x x]
  rw [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_lt ((lt_div_iff₀ hc).mp hy₂)

/-- The same threshold proof works on the whole punctured domain and on either
nonempty approach. For threshold `M`, make the radicand at most `(1/M)²`. -/
private theorem root_threshold {S : Set ℝ} (hs : S ⊆ {y : ℝ | 1 < y ^ 2})
    (hne : (𝓝[S] x).NeBot) :
    (Tendsto (fun y : ℝ => 1 / Real.sqrt (y ^ 2 - 1)) (𝓝[S] x) atTop ↔ x ^ 2 = 1) ∧
      ¬ Tendsto (fun y : ℝ => 1 / Real.sqrt (y ^ 2 - 1)) (𝓝[S] x) atBot := by
  have hnear : ∀ δ : ℝ, 0 < δ → ∃ y ∈ S, |y - x| < δ := by
    intro δ hδ
    have h : ∀ᶠ y in 𝓝[S] x, |y - x| < δ :=
      (eventually_near S x _).mpr ⟨δ, hδ, fun _ _ hy => hy⟩
    exact (eventually_mem_nhdsWithin.and h).exists
  have hpos : ∀ y ∈ S, 0 < Real.sqrt (y ^ 2 - 1) :=
    fun _ hy => Real.sqrt_pos.mpr (sub_pos.mpr (hs hy))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    rcases lt_trichotomy (x ^ 2) 1 with hx | hx | hx
    · obtain ⟨δ, hδ, hd⟩ := square_radius x (1 - x ^ 2) (sub_pos.mpr hx)
      obtain ⟨y, hy, hyδ⟩ := hnear δ hδ
      linarith [(abs_lt.mp (hd y hyδ)).2, show 1 < y ^ 2 from hs hy]
    · exact hx
    · let a := (x ^ 2 - 1) / 2
      have ha : 0 < a := half_pos (sub_pos.mpr hx)
      have hra : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      obtain ⟨δ, hδ, hd⟩ := square_radius x a ha
      obtain ⟨η, hη, he⟩ := (eventually_near S x _).mp
        (tendsto_atTop.mp h (1 / Real.sqrt a + 1))
      obtain ⟨y, hy, hyd⟩ := hnear (min δ η) (lt_min hδ hη)
      obtain ⟨hyδ, hyη⟩ := lt_min_iff.mp hyd
      have hlow : a ≤ y ^ 2 - 1 := by
        have h₁ := (abs_lt.mp (hd y hyδ)).1
        dsimp [a] at h₁ ⊢
        linarith
      have hupper := one_div_le_one_div_of_le hra (Real.sqrt_le_sqrt hlow)
      linarith [he y hy hyη]
  · intro hx
    apply top_thresholds.mpr
    intro M hM
    have hinv := one_div_pos.mpr hM
    obtain ⟨δ, hδ, hd⟩ := square_radius x ((1 / M) ^ 2) (pow_pos hinv _)
    apply (eventually_near S x _).mpr
    refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
    have hsqrt : Real.sqrt (y ^ 2 - 1) ≤ 1 / M :=
      (Real.sqrt_le_left hinv.le).mpr (by linarith [(abs_lt.mp (hd y hyδ)).2])
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (hpos y hy) hsqrt
  · intro h
    obtain ⟨y, hy, hneg⟩ := (eventually_mem_nhdsWithin.and (tendsto_atBot.mp h (-1))).exists
    linarith [one_div_pos.mpr (hpos y hy)]

theorem exercise_5_1_33 (x : ℝ) :
    let E := {y : ℝ | 1 < y ^ 2}
    let f := fun y : ℝ => 1 / Real.sqrt (y ^ 2 - 1)
    ((x ∈ derivedSet E ∧ Tendsto f (𝓝[E \ {x}] x) atTop) ↔ x = 1 ∨ x = -1) ∧
    (((𝓝[E ∩ Ioi x] x).NeBot ∧ Tendsto f (𝓝[E ∩ Ioi x] x) atTop) ↔ x = 1) ∧
    (((𝓝[E ∩ Iio x] x).NeBot ∧ Tendsto f (𝓝[E ∩ Iio x] x) atTop) ↔ x = -1) ∧
    (x ∈ derivedSet E → ¬ Tendsto f (𝓝[E \ {x}] x) atBot) ∧
    ((𝓝[E ∩ Ioi x] x).NeBot → ¬ Tendsto f (𝓝[E ∩ Ioi x] x) atBot) ∧
    ((𝓝[E ∩ Iio x] x).NeBot → ¬ Tendsto f (𝓝[E ∩ Iio x] x) atBot) := by
  intro E f
  have hr : (𝓝[E ∩ Ioi 1] 1).NeBot := by
    have he : E ∩ Ioi 1 = Ioi 1 := by
      apply inter_eq_right.mpr
      intro y hy
      change 1 < y ^ 2
      nlinarith [mem_Ioi.mp hy, sq_nonneg (y - 1)]
    rw [he]
    infer_instance
  have hl : (𝓝[E ∩ Iio (-1)] (-1)).NeBot := by
    have he : E ∩ Iio (-1) = Iio (-1) := by
      apply inter_eq_right.mpr
      intro y hy
      change 1 < y ^ 2
      nlinarith [mem_Iio.mp hy, sq_nonneg (y + 1)]
    rw [he]
    infer_instance
  have un : E \ {x} ⊆ E := sdiff_subset
  have rt : E ∩ Ioi x ⊆ E := inter_subset_left
  have lt : E ∩ Iio x ⊆ E := inter_subset_left
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hx => (root_threshold un
    ((p285_l11 E x).mp hx)).2, fun hn => (root_threshold rt hn).2,
    fun hn => (root_threshold lt hn).2⟩
  · rintro ⟨hx, h⟩
    exact sq_eq_one_iff.mp ((root_threshold un ((p285_l11 E x).mp hx)).1.mp h)
  · intro hx
    have hn : (𝓝[E \ {x}] x).NeBot := by
      rcases hx with rfl | rfl
      · exact hr.mono (nhdsWithin_mono _ (fun y hy => ⟨hy.1, (mem_Ioi.mp hy.2).ne'⟩))
      · exact hl.mono (nhdsWithin_mono _ (fun y hy => ⟨hy.1, (mem_Iio.mp hy.2).ne⟩))
    exact ⟨(p285_l11 E x).mpr hn, (root_threshold un hn).1.mpr (sq_eq_one_iff.mpr hx)⟩
  · rintro ⟨hn, h⟩
    rcases sq_eq_one_iff.mp ((root_threshold rt hn).1.mp h) with he | he
    · exact he
    have hu : ∀ᶠ y in 𝓝[E ∩ Ioi x] x, y < 1 :=
      (eventually_lt_nhds (show x < 1 by linarith)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hy₁⟩ := (eventually_mem_nhdsWithin.and hu).exists
    have hy₂ : -1 < y := by linarith [mem_Ioi.mp hy.2]
    nlinarith [show 1 < y ^ 2 from hy.1, mul_pos (sub_pos.mpr hy₁) (sub_pos.mpr hy₂)]
  · intro he
    subst x
    exact ⟨hr, (root_threshold rt hr).1.mpr (by norm_num)⟩
  · rintro ⟨hn, h⟩
    rcases sq_eq_one_iff.mp ((root_threshold lt hn).1.mp h) with he | he
    · have hu : ∀ᶠ y in 𝓝[E ∩ Iio x] x, -1 < y :=
        (eventually_gt_nhds (show -1 < x by linarith)).filter_mono nhdsWithin_le_nhds
      obtain ⟨y, hy, hy₁⟩ := (eventually_mem_nhdsWithin.and hu).exists
      have hy₂ : y < 1 := by linarith [mem_Iio.mp hy.2]
      nlinarith [show 1 < y ^ 2 from hy.1, mul_pos (sub_pos.mpr hy₁) (sub_pos.mpr hy₂)]
    · exact he
  · intro he
    subst x
    exact ⟨hl, (root_threshold lt hl).1.mpr (by norm_num)⟩

abbrev InfiniteLimitsOfReciprocalRootOfSquareMinusOne := exercise_5_1_33

theorem note_5_1_34 (E : Set ℝ) :
    ((atTop ⊓ 𝓟 E).NeBot ↔ ¬ BddAbove E) ∧
    ((atBot ⊓ 𝓟 E).NeBot ↔ ¬ BddBelow E) ∧
    (∀ a : ℝ, Ioi a ⊆ E → ¬ BddAbove E) ∧
    (∀ a : ℝ, Iio a ⊆ E → ¬ BddBelow E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← frequently_mem_iff_neBot, frequently_atTop', not_bddAbove_iff]
    exact forall_congr' fun _ => exists_congr fun _ => and_comm
  · rw [← frequently_mem_iff_neBot, frequently_atBot', not_bddBelow_iff]
    exact forall_congr' fun _ => exists_congr fun _ => and_comm
  · intro a ha
    apply not_bddAbove_iff.mpr
    intro b
    obtain ⟨y, hy⟩ := exists_gt (max a b)
    exact ⟨y, ha ((le_max_left _ _).trans_lt hy), (le_max_right _ _).trans_lt hy⟩
  · intro a ha
    apply not_bddBelow_iff.mpr
    intro b
    obtain ⟨y, hy⟩ := exists_lt (min a b)
    exact ⟨y, ha (hy.trans_le (min_le_left _ _)), hy.trans_le (min_le_right _ _)⟩

abbrev UnboundedDomainReplacesFiniteAccumulation := note_5_1_34

theorem exercise_5_1_34 (E : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :
    ((atTop ⊓ 𝓟 E).NeBot → (Tendsto f (atTop ⊓ 𝓟 E) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ y ≥ a, y ∈ E → |f y - L| < ε)) ∧
    ((atBot ⊓ 𝓟 E).NeBot → (Tendsto f (atBot ⊓ 𝓟 E) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ y ≤ a, y ∈ E → |f y - L| < ε)) := by
  constructor <;> intro h
  · simp only [Metric.tendsto_nhds, Real.dist_eq, eventually_inf_principal, eventually_atTop]
  · simp only [Metric.tendsto_nhds, Real.dist_eq, eventually_inf_principal, eventually_atBot]

abbrev FiniteLimitsOnEitherInfiniteTail := exercise_5_1_34

theorem exercise_5_1_35 (E : Set ℝ) (f : ℝ → ℝ) :
    ((atTop ⊓ 𝓟 E).NeBot → (Tendsto f (atTop ⊓ 𝓟 E) atTop ↔
      ∀ M : ℝ, 0 < M → ∃ a : ℝ, ∀ y ≥ a, y ∈ E → M ≤ f y)) ∧
    ((atBot ⊓ 𝓟 E).NeBot → (Tendsto f (atBot ⊓ 𝓟 E) atTop ↔
      ∀ M : ℝ, 0 < M → ∃ a : ℝ, ∀ y ≤ a, y ∈ E → M ≤ f y)) := by
  constructor <;> intro h
  · simp only [top_thresholds, eventually_inf_principal, eventually_atTop]
  · simp only [top_thresholds, eventually_inf_principal, eventually_atBot]

abbrev PositiveInfiniteLimitsOnEitherInfiniteTail := exercise_5_1_35

/-- Both source filters see only positive arguments of `f`. -/
theorem exercise_5_1_36 (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f atTop (𝓝 L) ↔ Tendsto (fun y : ℝ => f (1 / y)) (𝓝[>] 0) (𝓝 L) := by
  simp only [one_div]
  constructor
  · exact fun h => h.comp tendsto_inv_nhdsGT_zero
  · intro h
    simpa only [Function.comp_def, inv_inv] using
      h.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

abbrev ReciprocalSubstitutionAtPositiveInfinity := exercise_5_1_36

theorem exercise_5_1_37 (p : ℝ) :
    (0 < p → Tendsto (fun y : ℝ => y ^ p) atTop atTop) ∧
    (p = 0 → Tendsto (fun y : ℝ => y ^ p) atTop (𝓝 1)) ∧
    (p < 0 → Tendsto (fun y : ℝ => y ^ p) atTop (𝓝 0)) := by
  refine ⟨fun hp => tendsto_rpow_atTop hp, ?_, ?_⟩
  · intro hp
    simp only [hp, Real.rpow_zero]
    exact tendsto_const_nhds
  · intro hp
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp)

abbrev ClassifyRealPowersAtPositiveInfinity := exercise_5_1_37

theorem note_5_1_38 :
    Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[>] 0) atTop ∧
      Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[<] 0) (𝓝 0) := by
  exact ⟨exercise_5_1_29.2.1, exercise_5_1_29.1⟩

abbrev ReuseReciprocalExponentialLimitsAtZero := note_5_1_38

theorem exercise_5_1_38 :
    Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[>] 0) atTop ∧
      Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ => Real.exp (1 / y)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℝ => Real.exp (1 / y)) atBot (𝓝 1) := by
  refine ⟨note_5_1_38.1, note_5_1_38.2, ?_, ?_⟩
  · simpa only [one_div, Real.exp_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).rexp
  · simpa only [one_div, Real.exp_zero] using (tendsto_inv_atBot_zero (𝕜 := ℝ)).rexp

abbrev ReciprocalExponentialAtZeroAndBothInfinities := exercise_5_1_38

end Bruckner.ElementaryRealAnalysis.Chapter05
