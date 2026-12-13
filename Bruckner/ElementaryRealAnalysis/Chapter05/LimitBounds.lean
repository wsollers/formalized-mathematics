import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences
import Bruckner.ElementaryRealAnalysis.Chapter02.Boundedness
import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds

/-! §§5.2.1–2. A local upper bound includes the center if it belongs to the
domain. The positive lower bound is only on the deleted neighborhood.
Sequence index `n` represents position `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {E : Set ℝ} {x L K : ℝ} {f : ℝ → ℝ}

theorem theorem_5_10 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hg : Tendsto f (𝓝[E \ {x}] x) (𝓝 K)) : L = K := by
  obtain ⟨u, hE, hne, hu⟩ := (p292_l04 E x).mp hx
  exact Chapter02.theorem_2_8 (fun n => f (u n)) L K
    ((definition_5_4 hx f L).mp hf u hE hne hu)
    ((definition_5_4 hx f K).mp hg u hE hne hu)

abbrev UniqueRealFunctionLimit := @theorem_5_10

theorem note_102 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hg : Tendsto f (𝓝[E \ {x}] x) (𝓝 K)) (ε : ℝ) (hε : 0 < ε) :
    |L - K| < 2 * ε := by
  obtain ⟨a, ha, h₁⟩ := (definition_5_1 hx f L).mp hf ε hε
  obtain ⟨b, hb, h₂⟩ := (definition_5_1 hx f K).mp hg ε hε
  obtain ⟨y, ⟨hi, hy⟩, hn⟩ :=
    (Chapter04.p244_l18 E x).mp hx (min a b) (lt_min ha hb)
  obtain ⟨ha', hb'⟩ := lt_min_iff.mp ((p286_l24 x y (min a b)).1.mpr ⟨hi, hn⟩).2
  have ht := abs_add_le (L - f y) (f y - K)
  rw [show L - f y + (f y - K) = L - K by ring, abs_sub_comm L (f y)] at ht
  linarith [h₁ y hy hn ha', h₂ y hy hn hb']

abbrev CommonRadiusBoundsDistanceBetweenLimits := @note_102

theorem exercise_5_2_1 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hg : Tendsto f (𝓝[E \ {x}] x) (𝓝 K)) : L = K := by
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  linarith [note_102 hx hf hg (|L - K| / 2) (half_pos hp)]

abbrev UniqueFunctionLimitByEpsilonDelta := @exercise_5_2_1

theorem exercise_5_2_2 (x : ℝ) (f : ℝ → ℝ) :
    ∃ E : Set ℝ, x ∈ E ∧ x ∉ derivedSet E ∧
      (¬ ∃ u : ℕ → ℝ, (∀ n, u n ∈ E) ∧ (∀ n, u n ≠ x) ∧ Tendsto u atTop (𝓝 x)) ∧
      ∀ L : ℝ, Tendsto f (𝓝[E \ {x}] x) (𝓝 L) := by
  have hx : x ∉ derivedSet ({x} : Set ℝ) := by
    intro h
    obtain ⟨u, hu, hn, _⟩ := (p292_l04 _ _).mp h
    exact hn 0 (mem_singleton_iff.mp (hu 0))
  exact ⟨{x}, mem_singleton _, hx, mt (p292_l04 _ _).mpr hx, p286_l14 hx f⟩

abbrev SingletonAdmitsNoTestSequenceAndEveryLimit := exercise_5_2_2

theorem p302_l20 {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ n, |u n| ≤ M := by
  exact (Chapter02.p071_l28 u).mp (Chapter02.theorem_2_11 u ⟨L, hu⟩)

abbrev UniformMagnitudeBoundForConvergentSequence := @p302_l20

theorem p303_l11 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ E ∩ Ioo (x - c) (x + c), y ≠ x →
      |f y - L| < 1 ∧ |f y| < |L| + 1 := by
  obtain ⟨c, hc, h⟩ := (definition_5_1 hx f L).mp hf 1 zero_lt_one
  refine ⟨c, hc, ?_⟩
  rintro y ⟨hy, hi⟩ hn
  have he := h y hy hn ((p286_l24 x y c).1.mpr ⟨hi, hn⟩).2
  refine ⟨he, ?_⟩
  calc
    |f y| = |f y - L + L| := by rw [sub_add_cancel]
    _ ≤ |f y - L| + |L| := abs_add_le _ _
    _ < |L| + 1 := by linarith

abbrev UnitErrorBoundsPuncturedFunctionValues := @p303_l11

theorem theorem_5_11 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ y ∈ E ∩ Ioo (x - c) (x + c), |f y| ≤ M := by
  obtain ⟨c, hc, h⟩ := p303_l11 hx hf
  refine ⟨c, hc, ?_⟩
  by_cases hmem : x ∈ E
  · refine ⟨|L| + 1 + |f x|, ?_⟩
    intro y hy
    by_cases hn : y = x
    · subst y
      linarith [abs_nonneg L]
    · linarith [(h y hy hn).2, abs_nonneg (f x)]
  · refine ⟨|L| + 1, ?_⟩
    intro y hy
    exact (h y hy (fun he => hmem (he ▸ hy.1))).2.le

abbrev FiniteLimitGivesLocalBoundIncludingCenter := @theorem_5_11

private theorem nonzeroRealsAccumulate (x : ℝ) : x ∈ derivedSet {y : ℝ | y ≠ 0} := by
  change x ∈ derivedSet ({(0 : ℝ)}ᶜ : Set ℝ)
  rw [← derivedSet_closure, closure_compl_singleton, Chapter04.example_4_6_4]
  exact mem_univ _

theorem p302_l23 :
    ¬ Chapter04.GloballyBoundedOn (fun y => 1 / y) {y : ℝ | y ≠ 0} ∧
    (∀ x : ℝ, x ≠ 0 → x ∈ derivedSet {y : ℝ | y ≠ 0} ∧
      Tendsto (fun y => 1 / y) (𝓝[{y : ℝ | y ≠ 0} \ {x}] x) (𝓝 (1 / x))) ∧
    Chapter04.LocallyBoundedOn (fun y => 1 / y) {y : ℝ | y ≠ 0} := by
  have hlim (x : ℝ) (hx : x ≠ 0) :
      Tendsto (fun y => 1 / y) (𝓝[{y : ℝ | y ≠ 0} \ {x}] x) (𝓝 (1 / x)) := by
    have hid : Tendsto (fun y : ℝ => y) (𝓝[{y : ℝ | y ≠ 0} \ {x}] x) (𝓝 x) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds (x := (1 : ℝ))).div hid hx
  refine ⟨?_, fun x hx => ⟨nonzeroRealsAccumulate x, hlim x hx⟩, ?_⟩
  · rintro ⟨M, hM⟩
    exact Chapter04.example_4_19.2.1 ⟨M, fun y hy => hM y hy.1.ne'⟩
  · exact fun x hx => theorem_5_11 (nonzeroRealsAccumulate x) (hlim x hx)

abbrev ReciprocalHasLimitsAndLocalButNotGlobalBounds := p302_l23

private theorem puncturedInterval {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝[E \ {x}] x, P y) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ E ∩ Ioo (x - c) (x + c), y ≠ x → P y := by
  have hm : {y | P y} ∈ 𝓝[E \ {x}] x := h
  obtain ⟨c, hc, hb⟩ := Metric.mem_nhdsWithin_iff.mp hm
  rw [Real.ball_eq_Ioo] at hb
  exact ⟨c, hc, fun y hy hn => hb ⟨hy.2, hy.1, hn⟩⟩

theorem theorem_5_12 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hL : L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℝ, 0 < m ∧
      ∀ y ∈ E ∩ Ioo (x - c) (x + c), y ≠ x → m ≤ |f y| := by
  have hp := abs_pos.mpr hL
  obtain ⟨c, hc, hb⟩ := puncturedInterval (hf.abs.eventually (lt_mem_nhds (half_lt_self hp)))
  exact ⟨c, hc, |L| / 2, half_pos hp, fun y hy hn => (hb y hy hn).le⟩

abbrev NonzeroLimitBoundsMagnitudeAwayFromZero := @theorem_5_12

private theorem shrinkingIntervals {u : ℕ → ℝ}
    (h : ∀ n : ℕ, u n ∈ Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1))) :
    Tendsto u atTop (𝓝 x) := by
  simp only [← Real.ball_eq_Ioo, Metric.mem_ball] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (fun _ => dist_nonneg) (fun n => (h n).le)

/-- Exceeding the value at the center as well as the counting index keeps
every selected point in the deleted domain. -/
theorem note_103
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ y ∈ E ∩ Ioo (x - c) (x + c), |f y| ≤ M) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ E) ∧ (∀ n, u n ≠ x) ∧
      (∀ n : ℕ, u n ∈ Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1))) ∧
      (∀ n : ℕ, (n : ℝ) + 1 < |f (u n)|) ∧ Tendsto u atTop (𝓝 x) := by
  have pick (n : ℕ) : ∃ y ∈ E, y ≠ x ∧
      y ∈ Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∧
      (n : ℝ) + 1 < |f y| := by
    let r := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by unfold r; positivity
    have hb : ¬ ∀ y ∈ E ∩ Ioo (x - r) (x + r), |f y| ≤ max ((n : ℝ) + 1) |f x| :=
      fun hle => h ⟨r, hr, _, hle⟩
    obtain ⟨y, hy⟩ := not_forall.mp hb
    obtain ⟨⟨hyE, hi⟩, hgt⟩ := Classical.not_imp.mp hy
    obtain ⟨hn, hx⟩ := max_lt_iff.mp (lt_of_not_ge hgt)
    refine ⟨y, hyE, ?_, hi, hn⟩
    intro he
    subst y
    exact lt_irrefl _ hx
  choose u hE hne hi hlarge using pick
  exact ⟨u, hE, hne, hi, hlarge, shrinkingIntervals hi⟩

abbrev UnboundedNeighborhoodsGiveEscapingSequence := @note_103

theorem exercise_5_2_3 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ y ∈ E ∩ Ioo (x - c) (x + c), |f y| ≤ M := by
  by_contra h
  obtain ⟨u, hE, hne, _, hlarge, hu⟩ := note_103 h
  obtain ⟨M, hM⟩ := p302_l20 ((definition_5_4 hx f L).mp hf u hE hne hu)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  linarith [hlarge n, hM n]

abbrev LocalBoundBySequentialLimit := @exercise_5_2_3

theorem exercise_5_2_4 :
    (0 : ℝ) ∈ derivedSet {y : ℝ | y ≠ 0} ∧
      ¬ ∃ L : ℝ, Tendsto (fun y => 1 / y) (𝓝[{y : ℝ | y ≠ 0} \ {0}] 0) (𝓝 L) := by
  refine ⟨nonzeroRealsAccumulate 0, ?_⟩
  rintro ⟨L, h⟩
  obtain ⟨c, hc, M, hM⟩ := theorem_5_11 (nonzeroRealsAccumulate 0) h
  have hp : 0 < |M| + 1 := by positivity
  obtain ⟨y, hy, hsmall⟩ := exists_between (lt_min hc (one_div_pos.mpr hp))
  obtain ⟨hyc, hym⟩ := lt_min_iff.mp hsmall
  have hb := hM y ⟨hy.ne', by constructor <;> linarith⟩
  have hgt := (lt_one_div hp hy).mpr hym
  linarith [le_abs_self M, le_abs_self (1 / y)]

abbrev ReciprocalLimitAtZeroExcludedByLocalBound := exercise_5_2_4

theorem exercise_5_2_5 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hL : L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℝ, 0 < m ∧
      ∀ y ∈ E ∩ Ioo (x - c) (x + c), y ≠ x → m ≤ |f y| := by
  have hp := half_pos (abs_pos.mpr hL)
  obtain ⟨c, hc, h⟩ := (definition_5_1 hx f L).mp hf _ hp
  refine ⟨c, hc, |L| / 2, hp, ?_⟩
  rintro y ⟨hy, hi⟩ hn
  have he := h y hy hn ((p286_l24 x y c).1.mpr ⟨hi, hn⟩).2
  have ht := abs_add_le (L - f y) (f y)
  rw [sub_add_cancel, abs_sub_comm L (f y)] at ht
  linarith

abbrev PositiveLowerBoundByEpsilonDelta := @exercise_5_2_5

theorem exercise_5_2_6 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hL : L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℝ, 0 < m ∧
      ∀ y ∈ E ∩ Ioo (x - c) (x + c), y ≠ x → m ≤ |f y| := by
  by_contra! h
  have pick (n : ℕ) : ∃ y ∈ E, y ≠ x ∧
      y ∈ Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∧
      |f y| < 1 / ((n : ℝ) + 1) := by
    have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨hy, hi⟩, hn, hs⟩ := h _ hr _ hr
    exact ⟨y, hy, hn, hi, hs⟩
  choose u hE hne hi hsmall using pick
  have hu := (definition_5_4 hx f L).mp hf u hE hne (shrinkingIntervals hi)
  have hzero : |L| ≤ 0 := le_of_tendsto_of_tendsto' hu.abs
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n => (hsmall n).le)
  exact (abs_pos.mpr hL).not_ge hzero

abbrev PositiveLowerBoundBySequentialLimit := @exercise_5_2_6

theorem exercise_5_2_7 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hL : L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℝ, 0 < m ∧
      ∀ y ∈ E ∩ Ioo (x - c) (x + c), y ≠ x → m ≤ |f y| := by
  let D := E ∩ {y | f y ≠ 0}
  have hne : {y | f y ≠ 0} ∈ 𝓝[E \ {x}] x := hf.eventually_ne hL
  have heq : 𝓝[D \ {x}] x = 𝓝[E \ {x}] x := by
    have hs : D \ {x} = (E \ {x}) ∩ {y | f y ≠ 0} := by
      ext y
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [hs, nhdsWithin_inter_of_mem' hne]
  have hD : x ∈ derivedSet D := by
    rw [p285_l11, heq]
    exact (p285_l11 E x).mp hx
  have hr : Tendsto (fun y => 1 / f y) (𝓝[D \ {x}] x) (𝓝 (1 / L)) := by
    rw [heq]
    exact (tendsto_const_nhds (x := (1 : ℝ))).div hf hL
  obtain ⟨c, hc, M, hM⟩ := theorem_5_11 hD hr
  have hb : ∀ᶠ y in 𝓝[D \ {x}] x, |1 / f y| ≤ M := by
    change {y | |1 / f y| ≤ M} ∈ 𝓝[D \ {x}] x
    refine Metric.mem_nhdsWithin_iff.mpr ⟨c, hc, ?_⟩
    rw [Real.ball_eq_Ioo]
    exact fun y hy => hM y ⟨hy.2.1, hy.1⟩
  rw [heq] at hb
  obtain ⟨d, hd, hd'⟩ := puncturedInterval ((hf.eventually_ne hL).and hb)
  have hp : 0 < |M| + 1 := by positivity
  refine ⟨d, hd, 1 / (|M| + 1), one_div_pos.mpr hp, ?_⟩
  intro y hy hn
  obtain ⟨hfy, hbound⟩ := hd' y hy hn
  apply (one_div_le hp (abs_pos.mpr hfy)).mpr
  rw [abs_one_div] at hbound
  linarith [le_abs_self M]

abbrev PositiveLowerBoundFromBoundedReciprocal := @exercise_5_2_7

end Bruckner.ElementaryRealAnalysis.Chapter05
