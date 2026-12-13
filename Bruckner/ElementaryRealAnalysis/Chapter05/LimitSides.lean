import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IsLUB

/-! §5.1.4. Restrict the domain before taking the limit. In particular a
one-sided limit requires points of that side arbitrarily near the center. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {E : Set ℝ} {x : ℝ}

/-- Take `S = E ∩ Iio x` or `S = E ∩ Ioi x`. The extra puncture does nothing. -/
theorem p296_l08 {S : Set ℝ} (hs : x ∉ S) (hne : (𝓝[S] x).NeBot)
    {f g : ℝ → ℝ} (h : EqOn f g S) (L : ℝ) :
    x ∈ derivedSet S ∧
      (Tendsto f (𝓝[S] x) (𝓝 L) ↔ Tendsto g (𝓝[S \ {x}] x) (𝓝 L)) := by
  have he : S \ {x} = S :=
    Subset.antisymm sdiff_subset (fun y hy => ⟨hy, fun e => hs ((mem_singleton_iff.mp e) ▸ hy)⟩)
  rw [p285_l11, he]
  exact ⟨hne, tendsto_congr' h.eventuallyEq_nhdsWithin⟩

abbrev OneSidedLimitsAreRestrictedOrdinaryLimits := @p296_l08

namespace LimitSides

theorem eventually_near (S : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
    (∀ᶠ y in 𝓝[S] x, P y) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, |y - x| < δ → P y := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [Real.dist_eq]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy hd
    exact h hd hy
  · intro h y hd hy
    exact h y hy hd

theorem eventually_right (E : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
    (∀ᶠ y in 𝓝[E ∩ Ioi x] x, P y) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E, x < y → y < x + δ → P y := by
  rw [eventually_near]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy hxy hd
    apply h y ⟨hy, hxy⟩
    rw [abs_of_pos (sub_pos.mpr hxy)]
    linarith
  · rintro h y ⟨hy, hxy⟩ hd
    exact h y hy hxy (by linarith [(abs_lt.mp hd).2])

theorem eventually_left (E : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
    (∀ᶠ y in 𝓝[E ∩ Iio x] x, P y) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E, x - δ < y → y < x → P y := by
  rw [eventually_near]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy hd hyx
    apply h y ⟨hy, hyx⟩
    rw [abs_of_neg (sub_neg.mpr hyx)]
    linarith
  · rintro h y ⟨hy, hyx⟩ hd
    exact h y hy (by linarith [(abs_lt.mp hd).1]) hyx

/-- If no interval works, the bad points have infimum `x`, not attained.
Taking a strictly decreasing sequence of them avoids any monotonicity relaxation. -/
theorem right_test (E : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E, x < y → y < x + δ → P y) ↔
      ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, u n ∈ E) → (∀ n, x < u n) →
        Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, P (u n) := by
  constructor
  · rintro ⟨δ, hδ, h⟩ u _ hu hx ht
    exact (ht.eventually (eventually_lt_nhds (show x < x + δ by linarith))).mono
      fun n hn => h _ (hu n) (hx n) hn
  · intro h
    by_contra! hn
    let B := {y : ℝ | y ∈ E ∧ x < y ∧ ¬ P y}
    have hb : ∀ b > x, ∃ y ∈ B, y < b := by
      intro b hxb
      obtain ⟨y, hy, hxy, hyd, hp⟩ := hn (b - x) (sub_pos.mpr hxb)
      exact ⟨y, ⟨hy, hxy, hp⟩, by linarith⟩
    have hg : IsGLB B x := by
      refine ⟨fun _ hy => hy.2.1.le, ?_⟩
      intro b hlow
      by_contra! hxb
      obtain ⟨y, hy, hyb⟩ := hb b hxb
      exact hyb.not_ge (hlow hy)
    obtain ⟨y, hy, _⟩ := hb (x + 1) (by linarith)
    obtain ⟨u, ha, hx, ht, hu⟩ := hg.exists_seq_strictAnti_tendsto_of_notMem
      (fun hmem => lt_irrefl x hmem.2.1) ⟨y, hy⟩
    obtain ⟨n, hn'⟩ := (h u ha (fun n => (hu n).1) hx ht).exists
    exact (hu n).2.2 hn'

theorem left_test (E : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E, x - δ < y → y < x → P y) ↔
      ∀ u : ℕ → ℝ, StrictMono u → (∀ n, u n ∈ E) → (∀ n, u n < x) →
        Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, P (u n) := by
  constructor
  · rintro ⟨δ, hδ, h⟩ u _ hu hx ht
    exact (ht.eventually (eventually_gt_nhds (show x - δ < x by linarith))).mono
      fun n hn => h _ (hu n) hn (hx n)
  · intro h
    have hr := (right_test {y | -y ∈ E} (-x) (fun y => P (-y))).mpr
      (fun u ha hu hx ht => h (fun n => -u n) (fun _ _ hij => neg_lt_neg (ha hij)) hu
        (fun n => by simpa only [neg_neg] using neg_lt_neg (hx n))
        (by simpa only [neg_neg] using ht.neg))
    obtain ⟨δ, hδ, hd⟩ := hr
    refine ⟨δ, hδ, fun y hy h₁ h₂ => ?_⟩
    simpa only [neg_neg] using hd (-y) (show - -y ∈ E by simpa using hy)
      (by linarith) (by linarith)

end LimitSides

open LimitSides

theorem definition_5_7 (hx : (𝓝[E ∩ Ioi x] x).NeBot) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, x < y → y < x + δ → |f y - L| < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, eventually_right]

abbrev RightLimitByEpsilonDelta := @definition_5_7

theorem p296_l25 (hx : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, x - δ < y → y < x → |f y - L| < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, eventually_left]

abbrev LeftLimitByEpsilonDelta := @p296_l25

theorem exercise_5_1_25 (hx : (𝓝[E ∩ Ioi x] x).NeBot) (f : ℝ → ℝ) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ E, x < y → y < x + δ → |f y - L| < ε) ↔
    ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, u n ∈ E) → (∀ n, x < u n) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  constructor
  · intro h u ha hu hxu ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Real.dist_eq]
    exact (right_test E x (fun y => |f y - L| < ε)).mp (h ε hε) u ha hu hxu ht
  · intro h ε hε
    apply (right_test E x (fun y => |f y - L| < ε)).mpr
    intro u ha hu hxu ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h u ha hu hxu ht) ε hε

abbrev RightLimitTestsAgreeDirectly := @exercise_5_1_25

theorem definition_5_8 (hx : (𝓝[E ∩ Ioi x] x).NeBot) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 L) ↔
    ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, u n ∈ E) → (∀ n, x < u n) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  exact (definition_5_7 hx f L).trans (exercise_5_1_25 hx f L)

abbrev RightLimitByStrictlyDecreasingSequences := @definition_5_8

theorem p296_l26 (hx : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L) ↔
    ∀ u : ℕ → ℝ, StrictMono u → (∀ n, u n ∈ E) → (∀ n, u n < x) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  rw [p296_l25 hx]
  constructor
  · intro h u ha hu hux ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Real.dist_eq]
    exact (left_test E x (fun y => |f y - L| < ε)).mp (h ε hε) u ha hu hux ht
  · intro h ε hε
    apply (left_test E x (fun y => |f y - L| < ε)).mpr
    intro u ha hu hux ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h u ha hu hux ht) ε hε

abbrev LeftLimitByStrictlyIncreasingSequences := @p296_l26

theorem LimitSides.split (E : Set ℝ) (x : ℝ) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ↔
      Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 L) ∧ Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L) := by
  have he : E \ {x} = (E ∩ Ioi x) ∪ (E ∩ Iio x) := by
    ext y
    change y ∈ E ∧ y ≠ x ↔ (y ∈ E ∧ x < y) ∨ (y ∈ E ∧ y < x)
    rw [ne_iff_lt_or_gt, and_or_left, or_comm]
  rw [he, nhdsWithin_union, tendsto_sup]

theorem exercise_5_1_26 (hx : x ∈ derivedSet E)
    (hr : (𝓝[E ∩ Ioi x] x).NeBot) (hl : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ↔
      Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 L) ∧ Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L) := by
  exact LimitSides.split E x f L

abbrev CommonSideLimitIffOrdinaryLimit := @exercise_5_1_26

/-- The book uses the signed difference, not its absolute value. -/
def exercise_5_1_27_jump (E : Set ℝ) (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  (𝓝[E ∩ Ioi x] x).NeBot ∧ (𝓝[E ∩ Iio x] x).NeBot ∧
    ∃ R L : ℝ, Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 R) ∧
      Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L) ∧ R ≠ L ∧ R - L = d

abbrev HasSignedJump := exercise_5_1_27_jump

private theorem step_jump {d : ℝ} (hd : d ≠ 0) :
    HasSignedJump univ (fun y => if 2 < y then d else 0) 2 d := by
  unfold HasSignedJump exercise_5_1_27_jump
  rw [univ_inter, univ_inter]
  refine ⟨inferInstance, inferInstance, d, 0, ?_, ?_, hd, sub_zero d⟩
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    exact (if_pos (mem_Ioi.mp hy)).symm
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    exact (if_neg (mem_Iio.mp hy).not_gt).symm

theorem exercise_5_1_27 :
    HasSignedJump univ (fun y => if 2 < y then 3 else 0) 2 3 ∧
      HasSignedJump univ (fun y => if 2 < y then -3 else 0) 2 (-3) := by
  exact ⟨step_jump (by norm_num), step_jump (by norm_num)⟩

abbrev OppositeJumpsOfSizeThreeAtTwo := exercise_5_1_27

theorem p296_l06 :
    ∃ f : ℝ → ℝ, HasSignedJump univ f 2 3 ∧
      ¬ ∃ L : ℝ, Tendsto f (𝓝[univ \ {2}] 2) (𝓝 L) := by
  refine ⟨_, exercise_5_1_27.1, ?_⟩
  obtain ⟨hr, hl, R, L, hR, hL, hne, _⟩ := exercise_5_1_27.1
  have hs : univ ∩ Ioi (2 : ℝ) ⊆ univ \ {(2 : ℝ)} := fun _ hy =>
    ⟨hy.1, (mem_Ioi.mp hy.2).ne'⟩
  have hx := (p285_l11 univ 2).mpr (hr.mono (nhdsWithin_mono _ hs))
  rintro ⟨a, ha⟩
  obtain ⟨haR, haL⟩ := (exercise_5_1_26 hx hr hl _ a).mp ha
  exact hne ((tendsto_nhds_unique hR haR).trans (tendsto_nhds_unique haL hL))

abbrev BothSideLimitsWithoutOrdinaryLimit := p296_l06

theorem exercise_5_1_28 (x : ℝ) :
    (𝓝[({0} : Set ℝ)ᶜ ∩ Ioi x] x).NeBot ∧ (𝓝[({0} : Set ℝ)ᶜ ∩ Iio x] x).NeBot ∧
      Tendsto (fun y : ℝ => y / |y|) (𝓝[({0} : Set ℝ)ᶜ ∩ Ioi x] x)
        (𝓝 (if x < 0 then -1 else 1)) ∧
      Tendsto (fun y : ℝ => y / |y|) (𝓝[({0} : Set ℝ)ᶜ ∩ Iio x] x)
        (𝓝 (if 0 < x then 1 else -1)) := by
  have hr : ({0} : Set ℝ)ᶜ ∈ 𝓝[>] x := by
    by_cases hx : x = 0
    · subst x
      exact mem_of_superset self_mem_nhdsWithin (fun _ h => (mem_Ioi.mp h).ne')
    · exact mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hx)
  have hl : ({0} : Set ℝ)ᶜ ∈ 𝓝[<] x := by
    by_cases hx : x = 0
    · subst x
      exact mem_of_superset self_mem_nhdsWithin (fun _ h => (mem_Iio.mp h).ne)
    · exact mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hx)
  rw [nhdsWithin_inter_of_mem hr, nhdsWithin_inter_of_mem hl]
  have pos : ∀ y : ℝ, 0 < y → y / |y| = 1 :=
    fun y hy => by rw [abs_of_pos hy, div_self hy.ne']
  have neg : ∀ y : ℝ, y < 0 → y / |y| = -1 :=
    fun y hy => by rw [abs_of_neg hy, div_neg, div_self hy.ne]
  refine ⟨inferInstance, inferInstance, tendsto_const_nhds.congr' ?_,
    tendsto_const_nhds.congr' ?_⟩
  · by_cases hx : x < 0
    · filter_upwards [(eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds] with y hy
      exact (if_pos hx).trans (neg y hy).symm
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_neg hx).trans (pos y ((le_of_not_gt hx).trans_lt hy)).symm
  · by_cases hx : 0 < x
    · filter_upwards [(eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds] with y hy
      exact (if_pos hx).trans (pos y hy).symm
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_neg hx).trans (neg y ((mem_Iio.mp hy).trans_le (le_of_not_gt hx))).symm

abbrev SidesOfArgumentOverAbsoluteValue := exercise_5_1_28

theorem note_5_1_28 (x : ℝ) :
    (∃ L : ℝ, Tendsto (fun y : ℝ => y / |y|) (𝓝[({0} : Set ℝ)ᶜ ∩ Ioi x] x) (𝓝 L) ∧
      Tendsto (fun y : ℝ => y / |y|) (𝓝[({0} : Set ℝ)ᶜ ∩ Iio x] x) (𝓝 L)) ↔ x ≠ 0 := by
  obtain ⟨hr, hl, hR, hL⟩ := exercise_5_1_28 x
  constructor
  · rintro ⟨L, ha, hb⟩ rfl
    have h := (tendsto_nhds_unique hR ha).trans (tendsto_nhds_unique hb hL)
    norm_num at h
  · intro hx
    refine ⟨_, hR, ?_⟩
    rcases lt_or_gt_of_ne hx with h | h
    · simpa only [if_pos h, if_neg h.not_gt] using hL
    · simpa only [if_pos h, if_neg h.not_gt] using hL

abbrev SignQuotientSidesAgreePreciselyOffZero := note_5_1_28

theorem note_5_1_29 :
    (∀ z : ℝ, 0 < z → 0 < z ∧ z < Real.exp z) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) ∧
      Tendsto (fun n : ℕ => -1 / ((n : ℝ) + 1)) atTop (𝓝[<] 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun z hz => ⟨hz, by linarith [Real.add_one_le_exp z]⟩, ?_, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun n =>
      mem_Ioi.mpr (by positivity)⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      mem_Iio.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩
    simpa only [neg_zero, neg_div] using h.neg

abbrev ExponentialLowerBoundAndReciprocalApproaches := note_5_1_29

theorem exercise_5_1_29 :
    Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[>] 0) atTop ∧
      ¬ ∃ L : ℝ, Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[>] 0) (𝓝 L) := by
  have hr : Tendsto (fun y : ℝ => Real.exp (1 / y)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using Real.tendsto_exp_atTop.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine ⟨?_, hr, fun ⟨L, h⟩ => not_tendsto_nhds_of_tendsto_atTop hr L h⟩
  simpa only [Function.comp_def, one_div] using Real.tendsto_exp_atBot.comp
    (tendsto_inv_nhdsLT_zero (𝕜 := ℝ))

abbrev ReciprocalExponentialLeftZeroRightInfinite := exercise_5_1_29

theorem note_5_1_30 :
    (Ici (0 : ℝ) \ {0} = Ici 0 ∩ Ioi 0) ∧
      (𝓝[Ici (0 : ℝ) ∩ Ioi 0] 0).NeBot ∧ ¬ (𝓝[Ici (0 : ℝ) ∩ Iio 0] 0).NeBot := by
  have hr : Ici (0 : ℝ) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun _ h => (mem_Ioi.mp h).le)
  have hl : Ici (0 : ℝ) ∩ Iio 0 = ∅ := by
    exact eq_empty_of_forall_notMem (fun _ h => (mem_Iio.mp h.2).not_ge h.1)
  rw [hr, hl]
  refine ⟨?_, inferInstance, by simp⟩
  ext y
  change 0 ≤ y ∧ y ≠ 0 ↔ 0 < y
  exact ⟨fun h => h.1.lt_of_ne h.2.symm, fun h => ⟨h.le, h.ne'⟩⟩

abbrev NonnegativeDomainHasOnlyRightApproachAtZero := note_5_1_30

theorem exercise_5_1_30 :
    (0 : ℝ) ∈ derivedSet (Ici 0) ∧
      Tendsto Real.sqrt (𝓝[Ici 0 \ {0}] 0) (𝓝 0) ∧
      Tendsto Real.sqrt (𝓝[Ici 0 ∩ Ioi 0] 0) (𝓝 0) ∧
      (0 : ℝ) ∉ derivedSet (Ici 0 ∩ Iio 0) := by
  obtain ⟨he, hr, hl⟩ := note_5_1_30
  rw [p285_l11, he]
  have h : Tendsto Real.sqrt (𝓝[Ici 0 ∩ Ioi 0] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ici (0 : ℝ) ∩ Ioi 0)))
  refine ⟨hr, h, h, fun hacc => hl ?_⟩
  exact ((p285_l11 _ _).mp hacc).mono (nhdsWithin_mono _ sdiff_subset)

abbrev OrdinaryAndRightRootLimitsButNoLeftDomain := exercise_5_1_30

end Bruckner.ElementaryRealAnalysis.Chapter05
