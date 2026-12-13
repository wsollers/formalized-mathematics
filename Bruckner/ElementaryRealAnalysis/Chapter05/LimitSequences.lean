import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter02.Convergence
import Bruckner.ElementaryRealAnalysis.Chapter02.CountableCardinality
import Mathlib.Tactic.Choose
import Mathlib.Topology.Sequences

/-! §§5.1.2–3. Sequence index `n` denotes the book's position `n + 1`.
The square root is considered only on the nonnegative part of the domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Real

variable {E : Set ℝ} {x : ℝ}

theorem p292_l04 (E : Set ℝ) (x : ℝ) :
    x ∈ derivedSet E ↔ ∃ u : ℕ → ℝ, (∀ n, u n ∈ E) ∧ (∀ n, u n ≠ x) ∧
      Tendsto u atTop (𝓝 x) := by
  rw [p285_l11, ← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_seq_limit]
  simp only [Set.mem_sdiff, mem_singleton_iff, forall_and, and_assoc]

abbrev AccumulationIffPuncturedSequence := p292_l04

theorem p292_l07 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ E, y ≠ x → |y - x| < δ → |f y - L| < ε) ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ E) → (∀ n, u n ≠ x) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  constructor
  · intro h u hE hne hu
    apply (Chapter02.definition_2_6 _ _).mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    obtain ⟨N, hN⟩ := (Chapter02.definition_2_6 _ _).mp hu δ hδ
    exact ⟨N, fun n hn => hd _ (hE n) (hne n) (hN n hn)⟩
  · intro hs ε hε
    by_contra! h
    have pick (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hE hne hsmall hbad using pick
    have hu : Tendsto u atTop (𝓝 x) := by
      apply (Chapter02.definition_2_6 _ _).mpr
      intro δ hδ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ))
      exact ⟨N, fun n hn => (hsmall n).trans (hN n hn)⟩
    obtain ⟨N, hN⟩ := (Chapter02.definition_2_6 _ _).mp (hs u hE hne hu) ε hε
    exact (hbad N).not_gt (hN N le_rfl)

abbrev EpsilonDeltaIffSequentialLimit := @p292_l07

theorem definition_5_4 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ↔
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ E) → (∀ n, u n ≠ x) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  exact (definition_5_1 hx f L).trans (p292_l07 hx f L)

abbrev LimitByAllPuncturedSequences := @definition_5_4

private theorem realLineAccumulation (x : ℝ) : x ∈ derivedSet (Set.univ : Set ℝ) := by
  rw [Chapter04.example_4_6_4]
  exact mem_univ _

/-- Even when the limit is zero, the domain of the real square root
may have no points approaching the center. -/
theorem example_5_5_obstruction :
    ∃ f : ℝ → ℝ, (0 : ℝ) ∈ derivedSet (Set.univ : Set ℝ) ∧
      Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ (0 : ℝ) ∉ derivedSet {y | 0 ≤ f y} := by
  refine ⟨fun y => -|y|, realLineAccumulation 0, ?_, ?_⟩
  · have h : Continuous (fun y : ℝ => -|y|) := continuous_id.abs.neg
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  · intro h
    obtain ⟨u, hE, hne, _⟩ := (p292_l04 _ _).mp h
    exact hne 0 (abs_nonpos_iff.mp (neg_nonneg.mp (hE 0)))

abbrev SquareRootDomainCanLoseAccumulation := example_5_5_obstruction

theorem example_5_5_domain (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hL : 0 ≤ L)
    (hD : x ∈ derivedSet (E ∩ {y | 0 ≤ f y})) :
    Tendsto (fun y => √(f y)) (𝓝[(E ∩ {y | 0 ≤ f y}) \ {x}] x) (𝓝 (√L)) := by
  apply (definition_5_4 hD _ _).mpr
  intro u hE hne hu
  exact ((definition_5_4 hx f L).mp hf u (fun n => (hE n).1) hne hu).sqrt

abbrev SquareRootLimitOnItsRealDomain := @example_5_5_domain

theorem exercise_5_1_13 (x : ℝ) :
    Tendsto (fun y : ℝ => 4 - 12 * y) (𝓝[≠] x) (𝓝 (4 - 12 * x)) := by
  have h := definition_5_4 (realLineAccumulation x) (fun y => 4 - 12 * y) (4 - 12 * x)
  rw [← compl_eq_univ_sdiff] at h
  exact h.mpr fun _ _ _ hu => (hu.const_mul 12).const_sub 4

abbrev FourMinusTwelveTimesLimitBySequences := exercise_5_1_13

theorem exercise_5_1_14 (a b x : ℝ) :
    Tendsto (fun y : ℝ => a * y + b) (𝓝[≠] x) (𝓝 (a * x + b)) := by
  have h := definition_5_4 (realLineAccumulation x) (fun y => a * y + b) (a * x + b)
  rw [← compl_eq_univ_sdiff] at h
  exact h.mpr fun _ _ _ hu => (hu.const_mul a).add_const b

abbrev AffineLimitBySequences := exercise_5_1_14

theorem exercise_5_1_15 (x : ℝ) :
    Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] x) (𝓝 (x ^ 2)) := by
  have h := definition_5_4 (realLineAccumulation x) (fun y => y ^ 2) (x ^ 2)
  rw [← compl_eq_univ_sdiff] at h
  exact h.mpr fun _ _ _ hu => hu.pow 2

abbrev SquareLimitBySequences := exercise_5_1_15

private theorem signOnPositive {y : ℝ} (hy : 0 < y) : |y| / y = 1 := by
  rw [abs_of_pos hy, div_self hy.ne']

private theorem signOnNegative {y : ℝ} (hy : y < 0) : |y| / y = -1 := by
  rw [abs_of_neg hy, neg_div, div_self hy.ne]

theorem note_95 :
    ∃ u v : ℕ → ℝ, (∀ n, u n ≠ 0) ∧ (∀ n, v n ≠ 0) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto (fun n => |u n| / u n) atTop (𝓝 1) ∧
      Tendsto (fun n => |v n| / v n) atTop (𝓝 (-1)) := by
  let u (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, fun n => -u n, fun n => (hu n).ne', fun n => neg_ne_zero.mpr (hu n).ne',
    ht, by simpa only [neg_zero] using ht.neg, ?_, ?_⟩
  · exact tendsto_const_nhds.congr fun n => (signOnPositive (hu n)).symm
  · exact tendsto_const_nhds.congr fun n => (signOnNegative (neg_neg_of_pos (hu n))).symm

abbrev OppositeSequencesWithDifferentSignLimits := note_95

private theorem alongNonzero {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f (𝓝[≠] 0) (𝓝 L))
    (u : ℕ → ℝ) (hne : ∀ n, u n ≠ 0) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  have h := definition_5_4 (realLineAccumulation 0) f L
  rw [← compl_eq_univ_sdiff] at h
  exact h.mp hf u (fun _ => mem_univ _) hne hu

theorem exercise_5_1_16 :
    ¬ ∃ L : ℝ, Tendsto (fun y : ℝ => |y| / y) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, h⟩
  obtain ⟨u, v, hu, hv, htu, htv, hpu, hpv⟩ := note_95
  have h₁ := tendsto_nhds_unique hpu (alongNonzero h u hu htu)
  have h₂ := tendsto_nhds_unique hpv (alongNonzero h v hv htv)
  linarith

abbrev SignHasNoLimitBySequences := exercise_5_1_16

theorem exercise_5_1_17 :
    ¬ ∃ L : ℝ, Tendsto (fun y : ℝ => 1 / y) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, h⟩
  let u (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hne (n : ℕ) : u n ≠ 0 := by unfold u; positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (alongNonzero h u hne hu).mul hu
  have ho : Tendsto (fun n => 1 / u n * u n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_mul_cancel₀ 1 (hne n)).symm
  exact one_ne_zero ((tendsto_nhds_unique ho ht).trans (mul_zero L))

abbrev ReciprocalHasNoFiniteLimitBySequences := exercise_5_1_17

theorem exercise_5_1_18 :
    ¬ ∃ L : ℝ, Tendsto (fun y : ℝ => Real.sin (1 / y)) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, h⟩
  have phase (a : ℝ) (ha : 0 < a) : Real.sin a = L := by
    let u (n : ℕ) := (2 * π * (n : ℝ) + a)⁻¹
    have hne (n : ℕ) : u n ≠ 0 := by unfold u; positivity
    have hu : Tendsto u atTop (𝓝 0) :=
      (tendsto_mul_add_inv_atTop_nhds_zero (2 * π) a (by positivity)).comp
        tendsto_natCast_atTop_atTop
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (alongNonzero h u hne hu)
      (Eventually.of_forall fun n => ?_)
    change Real.sin a = Real.sin (1 / (2 * π * (n : ℝ) + a)⁻¹)
    rw [one_div, inv_inv, add_comm, mul_comm (2 * π), Real.sin_add_nat_mul_two_pi]
  have h₁ := phase π Real.pi_pos
  have h₂ := phase (π / 2) Real.pi_div_two_pos
  rw [Real.sin_pi] at h₁
  rw [Real.sin_pi_div_two] at h₂
  exact zero_ne_one (h₁.trans h₂.symm)

abbrev SineOfReciprocalOscillatesBySequences := exercise_5_1_18

private theorem rangeExceptions {u : ℕ → ℝ} {U : Set ℝ} (h : ∀ᶠ n in atTop, u n ∈ U) :
    (range u \ U).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply ((finite_lt_nat N).image u).subset
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  exact ⟨n, lt_of_not_ge fun hge => hn (hN n hge), rfl⟩

private theorem avoidExceptions {u : ℕ → ℝ} {S U : Set ℝ}
    (hu : Tendsto u atTop cofinite) (hS : ∀ n, u n ∈ S) (h : (S \ U).Finite) :
    ∀ᶠ n in atTop, u n ∈ U := by
  filter_upwards [hu.eventually h.eventually_cofinite_notMem] with n hn
  exact Classical.byContradiction fun hnot => hn ⟨hS n, hnot⟩

private theorem puncturedCofinite {u : ℕ → ℝ} (hne : ∀ n, u n ≠ x)
    (hu : Tendsto u atTop (𝓝 x)) : Tendsto u atTop cofinite := by
  have h : Tendsto u atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hne⟩
  exact h.mono_right (nhdsNE_le_cofinite x)

/-- Enumerating the union without repeats works even if the two sequences
overlap or have repetitions. Each neighborhood misses only finitely many
points of the union, and each punctured sequence eventually avoids any such
finite exceptional set. -/
private theorem commonImageLimit (f : ℝ → ℝ)
    (hall : ∀ w : ℕ → ℝ, (∀ n, w n ∈ E) → Function.Injective w → Tendsto w atTop (𝓝 x) →
      ∃ L : ℝ, Tendsto (fun n => f (w n)) atTop (𝓝 L))
    (u v : ℕ → ℝ) (huE : ∀ n, u n ∈ E) (hvE : ∀ n, v n ∈ E)
    (hux : ∀ n, u n ≠ x) (hvx : ∀ n, v n ≠ x)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x)) :
    ∃ L : ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 L) ∧
      Tendsto (fun n => f (v n)) atTop (𝓝 L) := by
  let S := range u ∪ range v
  have huS (n : ℕ) : u n ∈ S := Or.inl (mem_range_self n)
  have hvS (n : ℕ) : v n ∈ S := Or.inr (mem_range_self n)
  have huc := puncturedCofinite hux hu
  have hvc := puncturedCofinite hvx hv
  have hi : S.Infinite := by
    intro h
    obtain ⟨n, hn⟩ := (huc.eventually h.eventually_cofinite_notMem).exists
    exact hn (huS n)
  obtain ⟨e⟩ := Chapter02.exercise_2_3_9 S hi ((countable_range u).union (countable_range v))
  let w (n : ℕ) : ℝ := (e.symm n).val
  have hwS (n : ℕ) : w n ∈ S := (e.symm n).property
  have hcover : S ⊆ range w := by
    intro y hy
    exact ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩
  have hwi : Function.Injective w := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hw : Tendsto w atTop (𝓝 x) := by
    apply tendsto_iff_forall_eventually_mem.mpr
    intro U hU
    apply avoidExceptions (hwi.tendsto_cofinite.mono_left atTop_le_cofinite) hwS
    unfold S
    rw [union_sdiff_distrib]
    exact (rangeExceptions (hu.eventually_mem hU)).union (rangeExceptions (hv.eventually_mem hU))
  have hSE : S ⊆ E := union_subset (range_subset_iff.mpr huE) (range_subset_iff.mpr hvE)
  obtain ⟨L, hwf⟩ := hall w (fun n => hSE (hwS n)) hwi hw
  have hfin (U : Set ℝ) (hU : U ∈ 𝓝 L) : (S \ (f ⁻¹' U)).Finite := by
    apply (rangeExceptions (u := w) (U := f ⁻¹' U) (hwf.eventually_mem hU)).subset
    exact fun _ hy => ⟨hcover hy.1, hy.2⟩
  exact ⟨L, tendsto_iff_forall_eventually_mem.mpr fun U hU => avoidExceptions (U := f ⁻¹' U) huc huS (hfin U hU),
    tendsto_iff_forall_eventually_mem.mpr fun U hU => avoidExceptions (U := f ⁻¹' U) hvc hvS (hfin U hU)⟩

theorem exercise_5_1_19 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    (¬ ∃ L : ℝ, Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) ↔
      ∃ u : ℕ → ℝ, (∀ n, u n ∈ E) ∧ Function.Injective u ∧ Tendsto u atTop (𝓝 x) ∧
        ¬ ∃ L : ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  constructor
  · intro hf
    by_contra h
    have hall : ∀ w : ℕ → ℝ, (∀ n, w n ∈ E) → Function.Injective w → Tendsto w atTop (𝓝 x) →
        ∃ L : ℝ, Tendsto (fun n => f (w n)) atTop (𝓝 L) := by
      intro w hE hi hw
      exact Classical.byContradiction fun hd => h ⟨w, hE, hi, hw, hd⟩
    obtain ⟨u, huE, hux, hu⟩ := (p292_l04 E x).mp hx
    obtain ⟨L, hfu, _⟩ := commonImageLimit f hall u u huE huE hux hux hu hu
    refine hf ⟨L, (definition_5_4 hx f L).mpr ?_⟩
    intro v hvE hvx hv
    obtain ⟨M, huM, hvM⟩ := commonImageLimit f hall u v huE hvE hux hvx hu hv
    rwa [tendsto_nhds_unique hfu huM]
  · rintro ⟨u, hE, hi, hu, hd⟩ ⟨L, hf⟩
    have hne : ∀ᶠ n in atTop, u n ≠ x :=
      (hi.tendsto_cofinite.mono_left atTop_le_cofinite).eventually (eventually_cofinite_ne x)
    have hwithin : Tendsto u atTop (𝓝[E \ {x}] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, hne.mono fun n hn => ⟨hE n, hn⟩⟩
    exact hd ⟨L, hf.comp hwithin⟩

abbrev NoLimitIffDivergentImageOfDistinctSequence := @exercise_5_1_19

theorem exercise_5_1_20 (x : ℝ) :
    ¬ ∃ L : ℝ, Tendsto (Chapter04.RationalPoints.indicator (fun _ => (1 : ℝ)))
      (𝓝[≠] x) (𝓝 L) := by
  rintro ⟨L, hf⟩
  have hq : x ∈ derivedSet Chapter04.RationalPoints := by
    rw [Chapter04.example_4_6_5]
    exact mem_univ _
  have hi : x ∈ derivedSet Chapter04.RationalPointsᶜ := by
    have hd : Dense Chapter04.RationalPointsᶜ := dense_irrational
    rw [← derivedSet_closure, hd.closure_eq]
    exact realLineAccumulation x
  obtain ⟨u, hu, hne, ht⟩ := (p292_l04 _ _).mp hq
  obtain ⟨v, hv, hne', ht'⟩ := (p292_l04 _ _).mp hi
  have h := definition_5_4 (realLineAccumulation x)
    (Chapter04.RationalPoints.indicator (fun _ => (1 : ℝ))) L
  rw [← compl_eq_univ_sdiff] at h
  have h₁ : L = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (h.mp hf u (fun _ => mem_univ _) hne ht)
      tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    exact indicator_of_mem (hu n) _
  have h₀ : L = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (h.mp hf v (fun _ => mem_univ _) hne' ht')
      tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    exact indicator_of_notMem (hv n) _
  exact one_ne_zero (h₁.symm.trans h₀)

abbrev RationalIndicatorHasNoLimitAnywhere := exercise_5_1_20

theorem exercise_5_1_21 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => |f y|) (𝓝[E \ {x}] x) (𝓝 |L|) := by
  apply (definition_5_4 hx _ _).mpr
  intro u hE hne hu
  exact ((definition_5_4 hx f L).mp hf u hE hne hu).abs

abbrev AbsoluteValueLimitBySequences := @exercise_5_1_21

theorem note_96 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (h : 0 < L ∨ ∀ y ∈ E, 0 ≤ f y) :
    0 ≤ L ∧ (∀ᶠ y in 𝓝[E \ {x}] x, 0 ≤ f y) ∧
      𝓝[(E ∩ {y | 0 ≤ f y}) \ {x}] x = 𝓝[E \ {x}] x := by
  haveI : (𝓝[E \ {x}] x).NeBot := (p285_l11 E x).mp hx
  have hn : ∀ᶠ y in 𝓝[E \ {x}] x, 0 ≤ f y := by
    rcases h with hL | hE
    · exact (hf.eventually (lt_mem_nhds hL)).mono fun _ hy => hy.le
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hE y hy.1
  refine ⟨ge_of_tendsto hf hn, hn, ?_⟩
  rw [inter_comm E, inter_sdiff_assoc]
  exact nhdsWithin_inter_of_mem hn

abbrev TwoSufficientConditionsForTheSquareRootDomain := @note_96

theorem exercise_5_1_22 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (h : 0 < L ∨ ∀ y ∈ E, 0 ≤ f y) :
    0 ≤ L ∧ x ∈ derivedSet (E ∩ {y | 0 ≤ f y}) ∧
      Tendsto (fun y => √(f y)) (𝓝[(E ∩ {y | 0 ≤ f y}) \ {x}] x) (𝓝 (√L)) := by
  obtain ⟨hL, _, heq⟩ := note_96 hx f L hf h
  have hD : x ∈ derivedSet (E ∩ {y | 0 ≤ f y}) := by
    rw [p285_l11, heq]
    exact (p285_l11 E x).mp hx
  exact ⟨hL, hD, example_5_5_domain hx f L hf hL hD⟩

abbrev SquareRootLimitBySequences := @exercise_5_1_22

theorem p295_l04 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ E, y ≠ x → |y - x| < δ → |f y - L| < ε) ↔
    ∀ V : Set ℝ, IsOpen V → L ∈ V → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      MapsTo f ((E ∩ U) \ {x}) V := by
  constructor
  · intro h V hV hL
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hL)
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    rintro y ⟨⟨hy, hyU⟩, hne⟩
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq] at hyU ⊢
    exact hd y hy hne hyU
  · intro h ε hε
    obtain ⟨U, hU, hxU, hmap⟩ :=
      h (Metric.ball L ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    refine ⟨δ, hδ, ?_⟩
    intro y hy hne hd
    have hyU : y ∈ U := hsub (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
    simpa only [Metric.mem_ball, Real.dist_eq] using hmap (show y ∈ (E ∩ U) \ {x} from
      ⟨⟨hy, hyU⟩, hne⟩)

abbrev EpsilonDeltaIffOpenSetMapping := @p295_l04

theorem definition_5_6 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ↔
      ∀ V : Set ℝ, IsOpen V → L ∈ V → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
        MapsTo f ((E ∩ U) \ {x}) V := by
  exact (definition_5_1 hx f L).trans (p295_l04 hx f L)

abbrev LimitByOpenSetMapping := @definition_5_6

theorem exercise_5_1_23 :
    ¬ ∃ L : ℝ, Tendsto (fun y : ℝ => |y| / y) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hf⟩
  have h := definition_5_6 (realLineAccumulation 0) (fun y => |y| / y) L
  rw [← compl_eq_univ_sdiff] at h
  have both (V : Set ℝ) (hV : IsOpen V) (hL : L ∈ V) : 1 ∈ V ∧ -1 ∈ V := by
    obtain ⟨U, hU, h0, hmap⟩ := h.mp hf V hV hL
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    rw [Real.ball_eq_Ioo] at hsub
    have hp := half_pos hδ
    have hn := neg_neg_of_pos hp
    have hpos : δ / 2 ∈ U := hsub ⟨by linarith, by linarith⟩
    have hneg : -(δ / 2) ∈ U := hsub ⟨by linarith, by linarith⟩
    constructor
    · rw [← signOnPositive hp]
      exact hmap ⟨⟨mem_univ _, hpos⟩, hp.ne'⟩
    · rw [← signOnNegative hn]
      exact hmap ⟨⟨mem_univ _, hneg⟩, hn.ne⟩
  rcases le_or_gt L 0 with hL | hL
  · have h₁ := (both (Iio 1) isOpen_Iio (hL.trans_lt zero_lt_one)).1
    exact lt_irrefl _ (mem_Iio.mp h₁)
  · have h₂ := (both (Ioi 0) isOpen_Ioi hL).2
    exact (show ¬ (0 : ℝ) < -1 by norm_num) h₂

abbrev SignHasNoLimitByOpenSetMapping := exercise_5_1_23

/-- Direct comparison: a failed open-set test puts the center in the
closure of the bad points, yielding a sequence made entirely of them. -/
theorem exercise_5_1_24 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    (∀ u : ℕ → ℝ, (∀ n, u n ∈ E) → (∀ n, u n ≠ x) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f (u n)) atTop (𝓝 L)) ↔
    ∀ V : Set ℝ, IsOpen V → L ∈ V → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      MapsTo f ((E ∩ U) \ {x}) V := by
  constructor
  · intro hs V hV hL
    by_contra h
    have hbad : x ∈ closure ((E \ {x}) \ (f ⁻¹' V)) := by
      apply mem_closure_iff.mpr
      intro U hU hxU
      by_contra hmiss
      refine h ⟨U, hU, hxU, ?_⟩
      rintro y ⟨⟨hy, hyU⟩, hne⟩
      exact Classical.byContradiction fun hyV => hmiss ⟨y, hyU, ⟨hy, hne⟩, hyV⟩
    obtain ⟨u, hbadU, hu⟩ := mem_closure_iff_seq_limit.mp hbad
    have ht := hs u (fun n => (hbadU n).1.1) (fun n => (hbadU n).1.2) hu
    obtain ⟨n, hn⟩ := (ht.eventually_mem (hV.mem_nhds hL)).exists
    exact (hbadU n).2 hn
  · intro hm u hE hne hu
    apply tendsto_iff_forall_eventually_mem.mpr
    intro W hW
    obtain ⟨V, hsub, hV, hL⟩ := mem_nhds_iff.mp hW
    obtain ⟨U, hU, hxU, hmap⟩ := hm V hV hL
    filter_upwards [hu.eventually_mem (hU.mem_nhds hxU)] with n hn
    exact hsub (hmap ⟨⟨hE n, hn⟩, hne n⟩)

abbrev SequentialIffMappingLimitDirectly := @exercise_5_1_24

end Bruckner.ElementaryRealAnalysis.Chapter05
