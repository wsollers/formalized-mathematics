import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! # §2.13 · Upper and lower limits (PDF 109–116)

Index zero denotes the first term. Taking both extrema in `EReal` also
handles empty sets of real bounds. The two definition lemmas justify using
Mathlib's non-strict extended bounds in place of strict real bounds.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set
noncomputable section

abbrev seqUpper (x : ℕ → ℝ) : EReal := limsup (fun n => (x n : EReal)) atTop
abbrev seqLower (x : ℕ → ℝ) : EReal := liminf (fun n => (x n : EReal)) atTop

theorem p109_l23 (x : ℕ → ℝ) (L a b : ℝ) (hx : Tendsto x atTop (𝓝 L))
    (ha : a < L) (hb : L < b) :
    ∀ᶠ n in atTop, a < x n ∧ x n < b := by
  exact (hx.eventually (lt_mem_nhds ha)).and (hx.eventually (gt_mem_nhds hb))

abbrev EventualIntervalAboutLimit := p109_l23

namespace ExtremeLimits

variable {x : ℕ → ℝ} {r : ℝ}

theorem upper_le (h : ∀ᶠ n in atTop, x n ≤ r) : seqUpper x ≤ r := by
  exact (limsup_le_of_le) (h.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn)

theorem le_lower (h : ∀ᶠ n in atTop, r ≤ x n) : (r : EReal) ≤ seqLower x := by
  exact (le_liminf_of_le) (h.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn)

theorem below (h : seqUpper x < r) : ∀ᶠ n in atTop, x n < r := by
  exact (eventually_lt_of_limsup_lt h).mono fun _ hn => EReal.coe_lt_coe_iff.mp hn

theorem above (h : (r : EReal) < seqLower x) : ∀ᶠ n in atTop, r < x n := by
  exact (eventually_lt_of_lt_liminf h).mono fun _ hn => EReal.coe_lt_coe_iff.mp hn

theorem often_above (h : (r : EReal) < seqUpper x) : ∃ᶠ n in atTop, r < x n := by
  exact ((frequently_lt_of_lt_limsup) h).mono fun _ hn => EReal.coe_lt_coe_iff.mp hn

theorem often_below (h : seqLower x < r) : ∃ᶠ n in atTop, x n < r := by
  exact ((frequently_lt_of_liminf_lt) h).mono fun _ hn => EReal.coe_lt_coe_iff.mp hn

theorem le_upper (h : ∃ᶠ n in atTop, r ≤ x n) : (r : EReal) ≤ seqUpper x := by
  exact le_limsup_of_frequently_le (h.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn)

theorem lower_le (h : ∃ᶠ n in atTop, x n ≤ r) : seqLower x ≤ r := by
  exact liminf_le_of_frequently_le (h.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn)

end ExtremeLimits

open ExtremeLimits

theorem definition_2_44 (x : ℕ → ℝ) :
    seqUpper x = sInf (Real.toEReal '' {b : ℝ | ∃ N, ∀ n ≥ N, x n < b}) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨b, hb, rfl⟩
    exact upper_le ((eventually_atTop.2 hb).mono fun _ hn => hn.le)
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    exact hb'.not_ge (sInf_le ⟨b, eventually_atTop.1 (below hb), rfl⟩)

abbrev UpperLimitByStrictBounds := definition_2_44

theorem definition_2_45 (x : ℕ → ℝ) :
    seqLower x = sSup (Real.toEReal '' {a : ℝ | ∃ N, ∀ n ≥ N, a < x n}) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real h
    exact ha.not_ge (le_sSup ⟨a, eventually_atTop.1 (above ha'), rfl⟩)
  · apply sSup_le
    rintro _ ⟨a, ha, rfl⟩
    exact le_lower ((eventually_atTop.2 ha).mono fun _ hn => hn.le)

abbrev LowerLimitByStrictBounds := definition_2_45

theorem p111_l09 (x : ℕ → ℝ) :
    seqUpper x = ⊤ ↔ ¬ BddAbove (range x) := by
  constructor
  · rintro h ⟨b, hb⟩
    have hu := upper_le (x := x) (r := b) (Eventually.of_forall fun n => hb ⟨n, rfl⟩)
    exact (EReal.coe_lt_top b).not_ge (h ▸ hu)
  · intro h
    by_contra hne
    obtain ⟨b, hb, -⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.2 hne)
    exact h (isBoundedUnder_of_eventually_le (u := x) (a := b)
      ((below hb).mono fun _ hn => hn.le)).bddAbove_range

abbrev InfiniteUpperLimitIffUnboundedAbove := p111_l09

theorem p111_l16 (x : ℕ → ℝ) :
    seqLower x = ⊥ ↔ ¬ BddBelow (range x) := by
  constructor
  · rintro h ⟨a, ha⟩
    have hl := le_lower (x := x) (r := a) (Eventually.of_forall fun n => ha ⟨n, rfl⟩)
    exact (EReal.bot_lt_coe a).not_ge (h ▸ hl)
  · intro h
    by_contra hne
    obtain ⟨a, -, ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hne)
    exact h (isBoundedUnder_of_eventually_ge (u := x) (a := a)
      ((above ha).mono fun _ hn => hn.le)).bddBelow_range

abbrev InfiniteLowerLimitIffUnboundedBelow := p111_l16

theorem theorem_2_46 (x : ℕ → ℝ) : seqLower x ≤ seqUpper x := by
  exact liminf_le_limsup

abbrev LowerLimitLeUpperLimit := theorem_2_46

theorem p111_l13 (x : ℕ → ℝ) : seqUpper x = ⊥ ↔ Tendsto x atTop atBot := by
  rw [← EReal.tendsto_coe_nhds_bot_iff]
  constructor
  · intro h
    exact tendsto_of_liminf_eq_limsup (le_bot_iff.1 ((theorem_2_46 x).trans h.le)) h
  · exact fun h => h.limsup_eq

abbrev UpperLimitBottomIffTendsToBottom := p111_l13

theorem p111_l17 (x : ℕ → ℝ) : seqLower x = ⊤ ↔ Tendsto x atTop atTop := by
  rw [← EReal.tendsto_coe_nhds_top_iff]
  constructor
  · intro h
    exact tendsto_of_liminf_eq_limsup h (top_le_iff.1 (h.ge.trans (theorem_2_46 x)))
  · exact fun h => h.liminf_eq

abbrev LowerLimitTopIffTendsToTop := p111_l17

theorem p112_l14 (x : ℕ → ℝ) (a b : ℝ) (ha : (a : EReal) < seqUpper x)
    (hb : seqUpper x < b) :
    (∀ᶠ n in atTop, x n < b) ∧ {n | a ≤ x n}.Infinite := by
  exact ⟨below hb, Nat.frequently_atTop_iff_infinite.mp
    ((often_above ha).mono fun _ hn => hn.le)⟩

abbrev UpperLimitStraddlingBounds := p112_l14

theorem p112_l21 (x : ℕ → ℝ) (L : ℝ) :
    seqUpper x = L ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      (∀ n ≥ N, x n < L + ε) ∧ {n | N ≤ n ∧ L - ε < x n}.Infinite := by
  constructor
  · intro h ε hε
    have hu : seqUpper x < (↑(L + ε) : EReal) := by
      rw [h, EReal.coe_lt_coe_iff]; linarith
    have hl : (↑(L - ε) : EReal) < seqUpper x := by
      rw [h, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (below hu)
    refine ⟨N, hN, Nat.frequently_atTop_iff_infinite.mp ?_⟩
    exact ((often_above hl).and_eventually (eventually_ge_atTop N)).mono fun _ hn => ⟨hn.2, hn.1⟩
  · intro h
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨N, hN, -⟩ := h (b - L) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb))
      exact hb'.not_ge (upper_le (eventually_atTop.2 ⟨N, fun n hn => by linarith [hN n hn]⟩))
    · by_contra! hlt
      obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨N, -, hN⟩ := h (L - a) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha'))
      exact ha.not_ge (le_upper ((Nat.frequently_atTop_iff_infinite.mpr hN).mono
        fun n hn => by linarith [hn.2]))

abbrev UpperLimitEpsilonCharacterization := p112_l21

theorem p113_l08 (x : ℕ → ℝ) :
    (∀ n, (x n : EReal) ≤ ⨆ i ≥ n, (x i : EReal)) ∧
    Antitone (fun n => ⨆ i ≥ n, (x i : EReal)) := by
  constructor
  · exact fun n => le_iSup₂ (f := fun j (_ : n ≤ j) => (x j : EReal)) n le_rfl
  · intro m n h
    exact iSup₂_le fun i hi => le_iSup₂ (f := fun j (_ : m ≤ j) => (x j : EReal)) i (h.trans hi)

abbrev TailSupremaDecreaseAndDominate := p113_l08

theorem theorem_2_47 (x : ℕ → ℝ) :
    Tendsto (fun n => ⨆ i ≥ n, (x i : EReal)) atTop (𝓝 (seqUpper x)) ∧
    Tendsto (fun n => ⨅ i ≥ n, (x i : EReal)) atTop (𝓝 (seqLower x)) := by
  unfold seqUpper seqLower
  rw [limsup_eq_iInf_iSup_of_nat, liminf_eq_iSup_iInf_of_nat]
  constructor
  · exact tendsto_atTop_iInf (p113_l08 x).2
  · apply tendsto_atTop_iSup
    intro m n h
    exact le_iInf₂ fun i hi => iInf₂_le (f := fun j (_ : m ≤ j) => (x j : EReal)) i (h.trans hi)

abbrev TailExtremaConverge := theorem_2_47

theorem p113_l20 (x : ℕ → ℝ) (h : seqUpper x = ⊤) (n : ℕ) :
    (⨆ i ≥ n, (x i : EReal)) = ⊤ := by
  apply top_le_iff.mp
  unfold seqUpper at h
  rw [limsup_eq_iInf_iSup_of_nat] at h
  exact h.ge.trans (iInf_le _ n)

abbrev UnboundedEveryTailSupremum := p113_l20

theorem p113_l31 (x : ℕ → ℝ) (b : ℝ) (h : seqUpper x < b) :
    ∀ᶠ n in atTop, (⨆ i ≥ n, (x i : EReal)) ≤ b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (below h)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact iSup₂_le fun i hi => EReal.coe_le_coe_iff.mpr (hN i (hn.trans hi)).le

abbrev TailSupremaEventuallyBoundedAbove := p113_l31

theorem theorem_2_48 (x : ℕ → ℝ) (L : ℝ) :
    Tendsto x atTop (𝓝 L) ↔ seqUpper x = L ∧ seqLower x = L := by
  rw [← EReal.tendsto_coe]
  exact ⟨fun h => ⟨h.limsup_eq, h.liminf_eq⟩,
    fun h => tendsto_of_liminf_eq_limsup h.2 h.1⟩

abbrev FiniteLimitIffExtremeLimitsAgree := theorem_2_48

theorem exercise_2_13_4 (x : ℕ → ℝ) :
    seqUpper (fun n => -x n) = -seqLower x := by
  exact EReal.limsup_neg (v := fun n => (x n : EReal)) (f := atTop)

abbrev UpperLimitOfNegation := exercise_2_13_4

theorem exercise_2_13_5 (a b : ℕ → ℝ) (h : ∀ᶠ n in atTop, a n ≤ b n) :
    seqUpper a ≤ seqUpper b ∧ seqLower a ≤ seqLower b := by
  have he : ∀ᶠ n in atTop, (a n : EReal) ≤ b n := h.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn
  exact ⟨limsup_le_limsup he, liminf_le_liminf he⟩

abbrev ExtremeLimitsPreserveEventualOrder := exercise_2_13_5

theorem exercise_2_13_6 (x : ℕ → ℝ) :
    Tendsto x atTop atTop ↔ seqUpper x = ⊤ ∧ seqLower x = ⊤ := by
  rw [← EReal.tendsto_coe_nhds_top_iff]
  exact ⟨fun h => ⟨h.limsup_eq, h.liminf_eq⟩,
    fun h => tendsto_of_liminf_eq_limsup h.2 h.1⟩

abbrev BothExtremeLimitsInfinite := exercise_2_13_6

theorem exercise_2_13_7 (x : ℕ → ℝ) (L ε : ℝ) (h : seqUpper x = L) (hε : 0 < ε) :
    {n | L + ε < x n}.Finite ∧ {n | L - ε < x n}.Infinite := by
  obtain ⟨N, hN, hI⟩ := (p112_l21 x L).mp h ε hε
  refine ⟨(finite_lt_nat N).subset ?_, hI.mono fun _ hn => hn.2⟩
  exact fun n hn => lt_of_not_ge fun h' => (hN n h').not_ge (le_of_lt hn)

abbrev FiniteAndInfiniteUpperLimitExceedances := exercise_2_13_7

theorem exercise_2_13_8 (x : ℕ → ℝ) (h : Monotone x ∨ Antitone x) :
    ∃ L : EReal, Tendsto (fun n => (x n : EReal)) atTop (𝓝 L) ∧
      seqUpper x = L ∧ seqLower x = L := by
  rcases h with h | h
  · have ht := tendsto_atTop_iSup (EReal.coe_strictMono.monotone.comp h)
    exact ⟨_, ht, ht.limsup_eq, ht.liminf_eq⟩
  · have ht := tendsto_atTop_iInf (EReal.coe_strictMono.monotone.comp_antitone h)
    exact ⟨_, ht, ht.limsup_eq, ht.liminf_eq⟩

abbrev MonotoneExtendedLimit := exercise_2_13_8

theorem exercise_2_13_12 (s x t : ℕ → ℝ) (L : ℝ)
    (hs : Tendsto s atTop (𝓝 L)) (ht : Tendsto t atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, s n ≤ x n ∧ x n ≤ t n) : Tendsto x atTop (𝓝 L) := by
  have hl := (exercise_2_13_5 s x (h.mono fun _ hn => hn.1)).2
  have hu := (exercise_2_13_5 x t (h.mono fun _ hn => hn.2)).1
  rw [((theorem_2_48 s L).mp hs).2] at hl
  rw [((theorem_2_48 t L).mp ht).1] at hu
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hl hu)

abbrev SqueezeUsingExtremeLimits := exercise_2_13_12

theorem exercise_2_13_13 (x : ℕ → ℝ) (k : ℕ → ℕ) (hk : StrictMono k) :
    seqLower x ≤ seqLower (x ∘ k) ∧ seqLower (x ∘ k) ≤ seqUpper (x ∘ k) ∧
      seqUpper (x ∘ k) ≤ seqUpper x := by
  exact ⟨hk.tendsto_atTop.liminf_le_liminf_comp (u := fun i => (x i : EReal)),
    theorem_2_46 _, hk.tendsto_atTop.limsup_comp_le_limsup (u := fun i => (x i : EReal))⟩

abbrev SubsequenceExtremeLimits := exercise_2_13_13

abbrev RealSubsequenceLimits (x : ℕ → ℝ) : Set ℝ :=
  {t | ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 t)}

theorem exercise_2_13_15 (x : ℕ → ℝ) :
    (∀ t ∈ RealSubsequenceLimits x, seqLower x ≤ t ∧ (t : EReal) ≤ seqUpper x) ∧
    (∀ t : ℝ, seqUpper x = t → IsGreatest (RealSubsequenceLimits x) t) ∧
    (∀ t : ℝ, seqLower x = t → IsLeast (RealSubsequenceLimits x) t) ∧
    (seqUpper x = ⊤ ↔ ¬ BddAbove (range x)) ∧
    (seqLower x = ⊥ ↔ ¬ BddBelow (range x)) ∧
    (seqUpper x = ⊥ ↔ Tendsto x atTop atBot) ∧
    (seqLower x = ⊤ ↔ Tendsto x atTop atTop) := by
  have bounds : ∀ t ∈ RealSubsequenceLimits x, seqLower x ≤ t ∧ (t : EReal) ≤ seqUpper x := by
    rintro t ⟨k, hk, ht⟩
    obtain ⟨hl, -, hu⟩ := exercise_2_13_13 x k hk
    obtain ⟨hu', hl'⟩ := (theorem_2_48 _ _).mp ht
    exact ⟨hl.trans hl'.le, hu'.ge.trans hu⟩
  refine ⟨bounds, ?_, ?_, p111_l09 x, p111_l16 x, p111_l13 x, p111_l17 x⟩
  · intro t ht
    have h : MapClusterPt (seqUpper x) atTop (fun n => (x n : EReal)) := MapClusterPt.limsup
    rw [ht] at h
    obtain ⟨k, hk, hl⟩ := h.tendsto_subseq
    exact ⟨⟨k, hk, EReal.tendsto_coe.mp hl⟩,
      fun y hy => EReal.coe_le_coe_iff.mp ((bounds y hy).2.trans ht.le)⟩
  · intro t ht
    have h : MapClusterPt (seqLower x) atTop (fun n => (x n : EReal)) := MapClusterPt.liminf
    rw [ht] at h
    obtain ⟨k, hk, hl⟩ := h.tendsto_subseq
    exact ⟨⟨k, hk, EReal.tendsto_coe.mp hl⟩,
      fun y hy => EReal.coe_le_coe_iff.mp (ht.ge.trans (bounds y hy).1)⟩

abbrev ExtremeLimitsAndRealSubsequenceLimits := exercise_2_13_15

theorem note_2_13_15 (x : ℕ → ℝ) (ha : BddBelow (range x)) (hb : BddAbove (range x)) :
    ∃ a b : ℝ, seqLower x = a ∧ seqUpper x = b ∧
      IsLeast (RealSubsequenceLimits x) a ∧ IsGreatest (RealSubsequenceLimits x) b := by
  have hl : seqLower x ≠ ⊥ := fun h => (p111_l16 x).mp h ha
  have hu : seqUpper x ≠ ⊤ := fun h => (p111_l09 x).mp h hb
  have ha' := (EReal.coe_toReal
    (((theorem_2_46 x).trans_lt (lt_top_iff_ne_top.mpr hu)).ne) hl).symm
  have hb' := (EReal.coe_toReal hu
    (((bot_lt_iff_ne_bot.mpr hl).trans_le (theorem_2_46 x)).ne')).symm
  obtain ⟨-, hmax, hmin, -⟩ := exercise_2_13_15 x
  exact ⟨_, _, ha', hb', hmin _ ha', hmax _ hb'⟩

abbrev BoundedSubsequenceLimitExtrema := note_2_13_15

theorem exercise_2_13_14 (x : ℕ → ℝ) (h : RealSubsequenceLimits x = ∅) :
    (seqLower x = ⊤ ∧ seqUpper x = ⊤) ∨
    (seqLower x = ⊥ ∧ seqUpper x = ⊥) ∨
    (seqLower x = ⊥ ∧ seqUpper x = ⊤) := by
  have ends : ∀ z : EReal, (∀ t : ℝ, z = t → t ∈ RealSubsequenceLimits x) → z = ⊥ ∨ z = ⊤ := by
    intro z hz
    by_cases hb : z = ⊥
    · exact .inl hb
    by_cases ht : z = ⊤
    · exact .inr ht
    have hm := hz z.toReal (EReal.coe_toReal ht hb).symm
    rw [h] at hm
    exact False.elim hm
  obtain ⟨-, hu, hl, -⟩ := exercise_2_13_15 x
  rcases ends _ (fun t ht => (hl t ht).1) with hL | hL
  · rcases ends _ (fun t ht => (hu t ht).1) with hU | hU
    · exact .inr (.inl ⟨hL, hU⟩)
    · exact .inr (.inr ⟨hL, hU⟩)
  · exact .inl ⟨hL, top_le_iff.1 (hL.ge.trans (theorem_2_46 x))⟩

abbrev NoFiniteSubsequenceLimitTrichotomy := exercise_2_13_14

end
end Bruckner.ElementaryRealAnalysis.Chapter02
