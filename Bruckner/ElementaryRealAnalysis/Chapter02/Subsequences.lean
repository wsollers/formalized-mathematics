import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! # §2.11 · Selecting terms (PDF 100–105)

Position `k + 1` has index `k`; its selected position is `φ k + 1`.
Subsequences are compared as functions, not as lists of selected positions.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set

abbrev definition_2_37 (s t : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ t = s ∘ φ

abbrev IsRealSubsequence := definition_2_37

noncomputable def signedPairs (n : ℕ) : ℝ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℝ) + 1 else -(((n / 2 : ℕ) : ℝ) + 1)

theorem example_2_38 :
    StrictMono (fun k : ℕ => 2 * k) ∧
    (fun k : ℕ => (k : ℝ) + 1) = signedPairs ∘ (fun k => 2 * k) := by
  refine ⟨fun i j h => by omega, ?_⟩
  funext k
  simp only [Function.comp_apply, signedPairs, show 2 * k % 2 = 0 by omega,
    if_true, show 2 * k / 2 = k by omega]

abbrev PositiveTermsOfSignedPairs := example_2_38

theorem p100_l45 :
    definition_2_37 signedPairs (fun k => (k : ℝ) + 1) ∧
    definition_2_37 signedPairs (fun k => -((k : ℝ) + 1)) := by
  refine ⟨⟨fun k => 2 * k, example_2_38⟩, fun k => 2 * k + 1, fun i j h => by omega, ?_⟩
  funext k
  simp only [Function.comp_apply, signedPairs, if_neg (show (2 * k + 1) % 2 ≠ 0 by omega),
    show (2 * k + 1) / 2 = k by omega]

abbrev BothSignsOfCountingSequence := p100_l45

abbrev p101_l27 (s : ℕ → ℝ) (i : ℕ) : Prop := ∀ j > i, s j ≤ s i

abbrev IsTurnBackIndex := p101_l27

theorem p102_l04 (s : ℕ → ℝ) (h : {i | p101_l27 s i}.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, p101_l27 s (φ k)) ∧ Antitone (s ∘ φ) := by
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr h)
  refine ⟨φ, hφ, hp, fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hp i _ (hφ hlt)

abbrev InfinitelyManyTurnBackIndices := p102_l04

private theorem climb (s : ℕ → ℝ) (P : ℕ → Prop) (i : ℕ) (hi : P i)
    (h : ∀ j, P j → ∃ k > j, P k ∧ s j < s k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ) := by
  have advance (j : Subtype P) : ∃ k : Subtype P, j.val < k.val ∧ s j.val < s k.val := by
    obtain ⟨k, hk, hp, hs⟩ := h j.val j.property
    exact ⟨⟨k, hp⟩, hk, hs⟩
  choose f hf hf' using advance
  let u (n : ℕ) := f^[n] (⟨i, hi⟩ : Subtype P)
  have step (n : ℕ) : u (n + 1) = f (u n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n => (u n).val, strictMono_nat_of_lt_succ ?_, strictMono_nat_of_lt_succ ?_⟩
  · intro n
    rw [step]
    exact hf _
  · intro n
    simp only [Function.comp_apply, step]
    exact hf' _

theorem p102_l07 (s : ℕ → ℝ) (h : {i | p101_l27 s i}.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ) := by
  obtain ⟨b, hb⟩ := h.bddAbove
  apply climb s (fun i => b < i) (b + 1) (Nat.lt_succ_self b)
  intro i hi
  have hp : ¬ p101_l27 s i := fun h' => hi.not_ge (hb h')
  unfold p101_l27 at hp
  push Not at hp
  obtain ⟨j, hj, hsj⟩ := hp
  exact ⟨j, hj, hi.trans hj, hsj⟩

abbrev FinitelyManyTurnBackIndices := p102_l07

theorem theorem_2_39 (s : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (s ∘ φ) ∨ Antitone (s ∘ φ)) := by
  rcases Set.finite_or_infinite {i | p101_l27 s i} with hf | hi
  · obtain ⟨φ, hφ, hm⟩ := p102_l07 s hf
    exact ⟨φ, hφ, .inl hm.monotone⟩
  · obtain ⟨φ, hφ, _, hm⟩ := p102_l04 s hi
    exact ⟨φ, hφ, .inr hm⟩

abbrev MonotonicSubsequence := theorem_2_39

theorem exercise_2_11_1 (s : ℕ → ℝ) :
    definition_2_37 s s ∧ ¬ (definition_2_37 s s ∧ s ≠ s) ∧
    (∃ c : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ φ ≠ id ∧ c = c ∘ φ) := by
  refine ⟨⟨id, strictMono_id, rfl⟩, fun h => h.2 rfl, fun _ => 0, Nat.succ,
    fun _ _ h => Nat.succ_lt_succ h, ?_, rfl⟩
  exact fun h => Nat.succ_ne_zero 0 (congrFun h 0)

abbrev SubsequenceReflexivityAndProperness := exercise_2_11_1

theorem exercise_2_11_2 (s t u : ℕ → ℝ) (ht : definition_2_37 s t)
    (hu : definition_2_37 t u) : definition_2_37 s u := by
  obtain ⟨φ, hφ, rfl⟩ := ht
  obtain ⟨ψ, hψ, rfl⟩ := hu
  exact ⟨φ ∘ ψ, hφ.comp hψ, rfl⟩

abbrev SubsequenceTransitivity := exercise_2_11_2

theorem exercise_2_11_3 :
    ∃ s t u v : ℕ → ℝ, definition_2_37 s u ∧ definition_2_37 t v ∧
      ¬ definition_2_37 (s + t) (u + v) := by
  refine ⟨fun n => n, fun n => -(n : ℝ), fun n => n, fun n => -((n + 1 : ℕ) : ℝ),
    ⟨id, strictMono_id, rfl⟩, ⟨Nat.succ, fun _ _ h => Nat.succ_lt_succ h, rfl⟩, ?_⟩
  rintro ⟨φ, _, he⟩
  have h := congrFun he 0
  norm_num [Pi.add_apply, Function.comp_apply] at h

abbrev UnalignedSubsequencesNeedNotAdd := exercise_2_11_3

theorem exercise_2_11_4 (s t : ℕ → ℝ) (ht : definition_2_37 s t) :
    definition_2_37 (fun n => s n ^ 2) (fun n => t n ^ 2) := by
  obtain ⟨φ, hφ, rfl⟩ := ht
  exact ⟨φ, hφ, rfl⟩

abbrev SquaringPreservesSubsequences := exercise_2_11_4

theorem exercise_2_11_10 (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    k + 1 ≤ φ k + 1 := by
  exact Nat.succ_le_succ hφ.le_apply

abbrev SelectedPositionLowerBound := exercise_2_11_10

theorem exercise_2_11_5 (s : ℕ → ℝ) :
    {t | definition_2_37 s t}.Finite ↔ ∃ c : ℝ, ∀ᶠ n in atTop, s n = c := by
  constructor
  · intro h
    let omitAt (k i : ℕ) := if i < k then i else i + 1
    let D := {k : ℕ | s k ≠ s (k + 1)}
    have subset : MapsTo (fun k => s ∘ omitAt k) D {t | definition_2_37 s t} := by
      intro k _
      refine ⟨omitAt k, ?_, rfl⟩
      intro i j hij
      unfold omitAt
      split <;> split <;> omega
    have sep (i j : ℕ) (hi : i ∈ D) (hij : i < j) : s ∘ omitAt i ≠ s ∘ omitAt j := by
      intro he
      apply hi
      simpa [omitAt, hij] using (congrFun he i).symm
    have inj : InjOn (fun k => s ∘ omitAt k) D := by
      intro i hi j hj he
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact (sep i j hi hlt he).elim
      · exact heq
      · exact (sep j i hj hgt he.symm).elim
    obtain ⟨b, hb⟩ := (Set.Finite.of_injOn subset inj h).bddAbove
    refine ⟨s (b + 1), eventually_atTop.mpr ⟨b + 1, ?_⟩⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have he : s n = s (n + 1) := by
        by_contra hne
        exact (not_lt_of_ge (hb (show n ∈ D from hne))) hn
      exact he.symm.trans ih
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    let extend (f : Fin N → Fin (N + 1)) (i : ℕ) := if hi : i < N then s (f ⟨i, hi⟩) else c
    apply (Set.finite_range extend).subset
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨fun i => ⟨min (φ i) N, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
    funext i
    by_cases hi : i < N
    · simp only [extend, dif_pos hi, Function.comp_apply]
      change s (min (φ i) N) = s (φ i)
      rcases le_total (φ i) N with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, hN N le_rfl, hN _ h]
    · simp only [extend, dif_neg hi, Function.comp_apply]
      exact (hN _ ((le_of_not_gt hi).trans hφ.le_apply)).symm

abbrev FiniteSubsequenceFamilyIffEventuallyConstant := exercise_2_11_5

theorem exercise_2_11_6_a (s : ℕ → ℝ) :
    (∃ l, Tendsto s atTop (𝓝 l)) ↔
      ∀ t, definition_2_37 s t → ∃ l, Tendsto t atTop (𝓝 l) := by
  constructor
  · rintro ⟨l, hl⟩ _ ⟨φ, hφ, rfl⟩
    exact ⟨l, hl.comp hφ.tendsto_atTop⟩
  · exact fun h => h s (exercise_2_11_1 s).1

abbrev ConvergenceOfAllSubsequences := exercise_2_11_6_a

theorem exercise_2_11_6_b (s : ℕ → ℝ) :
    (BddAbove (range s) ∧ BddBelow (range s)) ↔
      ∀ t, definition_2_37 s t → BddAbove (range t) ∧ BddBelow (range t) := by
  constructor
  · rintro ⟨hu, hl⟩ _ ⟨φ, _, rfl⟩
    have hs : range (s ∘ φ) ⊆ range s := by
      rintro _ ⟨i, rfl⟩
      exact ⟨φ i, rfl⟩
    exact ⟨hu.mono hs, hl.mono hs⟩
  · exact fun h => h s (exercise_2_11_1 s).1

abbrev BoundednessOfAllSubsequences := exercise_2_11_6_b

theorem exercise_2_11_6_c (s : ℕ → ℝ) :
    (Monotone s ∨ Antitone s) ↔
      ∀ t, definition_2_37 s t → Monotone t ∨ Antitone t := by
  constructor
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact h.imp (fun hm => hm.comp hφ.monotone) (fun ha => ha.comp_monotone hφ.monotone)
  · exact fun h => h s (exercise_2_11_1 s).1

abbrev MonotonicityOfAllSubsequences := exercise_2_11_6_c

theorem theorem_2_40 (s : ℕ → ℝ) (h : BddAbove (range s) ∧ BddBelow (range s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, Tendsto (s ∘ φ) atTop (𝓝 l) := by
  obtain ⟨φ, hφ, hm⟩ := theorem_2_39 s
  have hb := (exercise_2_11_6_b s).mp h _ ⟨φ, hφ, rfl⟩
  refine ⟨φ, hφ, ?_⟩
  rcases hm with hm | ha
  · exact ⟨_, tendsto_atTop_ciSup hm hb.1⟩
  · exact ⟨_, tendsto_atTop_ciInf ha hb.2⟩

abbrev BoundedSequenceBolzanoWeierstrass := theorem_2_40

theorem exercise_2_11_19 (s : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (∀ l, Tendsto s atTop (𝓝 l) → Tendsto (s ∘ φ) atTop (𝓝 l)) ∧
    (Tendsto s atTop atTop → Tendsto (s ∘ φ) atTop atTop) ∧
    (Tendsto s atTop atBot → Tendsto (s ∘ φ) atTop atBot) := by
  exact ⟨fun _ h => h.comp hφ.tendsto_atTop, fun h => h.comp hφ.tendsto_atTop,
    fun h => h.comp hφ.tendsto_atTop⟩

abbrev FiniteAndInfiniteLimitsPassToSubsequences := exercise_2_11_19

theorem exercise_2_11_20 (s : ℕ → ℝ) (l : ℝ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto ((s ∘ φ) ∘ ψ) atTop (𝓝 l)) : Tendsto s atTop (𝓝 l) := by
  by_contra hn
  obtain ⟨S, hS, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ, hφ, hout⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ, _, ht⟩ := h φ hφ
  obtain ⟨i, hi⟩ := (ht.eventually_mem hS).exists
  exact hout (ψ i) hi

abbrev ConvergenceViaFurtherSubsequences := exercise_2_11_20

theorem exercise_2_11_27 (s : ℕ → ℝ) (l : ℝ)
    (hb : BddAbove (range s) ∧ BddBelow (range s))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ a, Tendsto (s ∘ φ) atTop (𝓝 a) → a = l) :
    Tendsto s atTop (𝓝 l) := by
  apply exercise_2_11_20
  intro φ hφ
  obtain ⟨ψ, hψ, a, ha⟩ := theorem_2_40 (s ∘ φ) ((exercise_2_11_6_b s).mp hb _ ⟨φ, hφ, rfl⟩)
  have he := h (φ ∘ ψ) (hφ.comp hψ) a ha
  exact ⟨ψ, hψ, he ▸ ha⟩

abbrev BoundedWithOnePossibleSubsequenceLimit := exercise_2_11_27

theorem exercise_2_11_7_d (s : ℕ → ℝ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ a, Tendsto (s ∘ φ) atTop (𝓝 a) → a = 0)
    (hb : BddAbove (range s) ∧ BddBelow (range s)) : Tendsto s atTop (𝓝 0) := by
  exact exercise_2_11_27 s 0 hb h

abbrev UniqueZeroSubsequenceLimitWithBounds := exercise_2_11_7_d

theorem exercise_2_11_28 (s : ℕ → ℝ) (hb : BddAbove (range s) ∧ BddBelow (range s))
    (hd : ¬ ∃ l, Tendsto s atTop (𝓝 l)) :
    ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧ ∃ a b : ℝ,
      Tendsto (s ∘ φ) atTop (𝓝 a) ∧ Tendsto (s ∘ ψ) atTop (𝓝 b) ∧
      Tendsto (fun k => |s (φ k) - s (ψ k)|) atTop (𝓝 |a - b|) ∧ 0 < |a - b| := by
  obtain ⟨ψ, hψ, b, hb'⟩ := theorem_2_40 s hb
  have hn : ¬ ∀ φ : ℕ → ℕ, StrictMono φ → ∀ a, Tendsto (s ∘ φ) atTop (𝓝 a) → a = b :=
    fun h => hd ⟨b, exercise_2_11_27 s b hb h⟩
  push Not at hn
  obtain ⟨φ, hφ, a, ha, hne⟩ := hn
  exact ⟨φ, ψ, hφ, hψ, a, b, ha, hb', (ha.sub hb').abs, abs_pos.mpr (sub_ne_zero.mpr hne)⟩

abbrev BoundedDivergenceSeparatesSubsequences := exercise_2_11_28

private theorem riseToLimit (s : ℕ → ℝ) (l : ℝ) (h : Tendsto s atTop (𝓝 l))
    (hf : ∃ᶠ i in atTop, s i < l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ) := by
  obtain ⟨i, hi⟩ := hf.exists
  apply climb s (fun k => s k < l) i hi
  intro j hj
  obtain ⟨k, hk, hkj, hsj⟩ :=
    (hf.and_eventually ((eventually_gt_atTop j).and (h.eventually (lt_mem_nhds hj)))).exists
  exact ⟨k, hkj, hk, hsj⟩

theorem exercise_2_11_26 (s : ℕ → ℝ) (l : ℝ) (h : Tendsto s atTop (𝓝 l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (s ∘ φ) ∨ Antitone (s ∘ φ)) ∧
      Tendsto (s ∘ φ) atTop (𝓝 l) := by
  have hf : ∃ᶠ i in atTop, s i < l ∨ s i = l ∨ l < s i :=
    Frequently.of_forall fun i => lt_trichotomy _ _
  rw [frequently_or_distrib, frequently_or_distrib] at hf
  rcases hf with hlt | he | hgt
  · obtain ⟨φ, hφ, hm⟩ := riseToLimit s l h hlt
    exact ⟨φ, hφ, .inl hm.monotone, h.comp hφ.tendsto_atTop⟩
  · obtain ⟨φ, hφ, heφ⟩ := extraction_of_frequently_atTop he
    refine ⟨φ, hφ, .inl ?_, h.comp hφ.tendsto_atTop⟩
    intro i j _
    exact (heφ i).le.trans (heφ j).ge
  · obtain ⟨φ, hφ, hm⟩ := riseToLimit (fun i => -s i) (-l) h.neg
      (hgt.mono fun _ hi => neg_lt_neg hi)
    exact ⟨φ, hφ, .inr (fun _ _ hij => neg_le_neg_iff.mp (hm.monotone hij)),
      h.comp hφ.tendsto_atTop⟩

abbrev MonotonicSelectionDirectlyFromLimit := exercise_2_11_26

private theorem unboundedRise (s : ℕ → ℝ) (h : ¬ BddAbove (range s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop atTop := by
  have large (n : ℕ) : ∃ i, (n : ℝ) < s i := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp h n
    exact ⟨i, hi⟩
  choose i hi using large
  have ht : Tendsto (s ∘ i) atTop atTop :=
    tendsto_atTop_mono (fun n => (hi n).le) tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hinj : Function.Injective (i ∘ φ) := by
    intro n m he
    exact hm.injective (congrArg s he)
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hinj.nat_tendsto_atTop
  exact ⟨(i ∘ φ) ∘ ψ, hψ', hm.comp hψ, ht.comp (hφ.comp hψ).tendsto_atTop⟩

private theorem unboundedStrict (s : ℕ → ℝ) (h : ¬ (BddAbove (range s) ∧ BddBelow (range s))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (s ∘ φ) ∨ StrictAnti (s ∘ φ)) ∧
      ¬ ∃ l, Tendsto (s ∘ φ) atTop (𝓝 l) := by
  by_cases hu : BddAbove (range s)
  · have hn : ¬ BddAbove (range fun i => -s i) := by
      rintro ⟨b, hb⟩
      apply h
      refine ⟨hu, -b, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact neg_le.mp (hb (mem_range_self n))
    obtain ⟨φ, hφ, hm, ht⟩ := unboundedRise _ hn
    refine ⟨φ, hφ, .inr (fun _ _ hij => neg_lt_neg_iff.mp (hm hij)), ?_⟩
    rintro ⟨l, hl⟩
    exact not_tendsto_nhds_of_tendsto_atTop ht (-l) hl.neg
  · obtain ⟨φ, hφ, hm, ht⟩ := unboundedRise s hu
    refine ⟨φ, hφ, .inl hm, ?_⟩
    rintro ⟨l, hl⟩
    exact not_tendsto_nhds_of_tendsto_atTop ht l hl

theorem exercise_2_11_18 (s : ℕ → ℝ) (h : ¬ (BddAbove (range s) ∧ BddBelow (range s))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (s ∘ φ) ∨ StrictAnti (s ∘ φ)) := by
  obtain ⟨φ, hφ, hm, _⟩ := unboundedStrict s h
  exact ⟨φ, hφ, hm⟩

abbrev StrictSelectionFromUnboundedness := exercise_2_11_18

theorem exercise_2_11_7_a (s : ℕ → ℝ)
    (h : ∀ t, definition_2_37 s t → (Monotone t ∨ Antitone t) → ∃ l, Tendsto t atTop (𝓝 l)) :
    BddAbove (range s) ∧ BddBelow (range s) := by
  by_contra hn
  obtain ⟨φ, hφ, hm, hd⟩ := unboundedStrict s hn
  exact hd (h _ ⟨φ, hφ, rfl⟩ (hm.imp StrictMono.monotone StrictAnti.antitone))

abbrev ConvergentMonotonicSelectionsForceBounds := exercise_2_11_7_a

theorem exercise_2_11_24 :
    ∃ s : ℕ → ℝ, (¬ ∃ l, Tendsto s atTop (𝓝 l)) ∧
      ∀ t, definition_2_37 s t → ¬ BddAbove (range t) := by
  let s (n : ℕ) : ℝ := (n : ℝ) + 1
  have ht : Tendsto s atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    exact not_tendsto_nhds_of_tendsto_atTop ht l hl
  · rintro _ ⟨φ, hφ, rfl⟩ ⟨b, hb⟩
    obtain ⟨i, hi⟩ := ((ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop b)).exists
    exact hi.not_ge (hb (mem_range_self i))

abbrev DivergenceWithoutBoundedSelections := exercise_2_11_24

theorem exercise_2_11_7_c :
    ∃ s : ℕ → ℝ, (∀ t, definition_2_37 s t → ∀ a, Tendsto t atTop (𝓝 a) → a = 0) ∧
      ¬ Tendsto s atTop (𝓝 0) := by
  obtain ⟨s, hd, hu⟩ := exercise_2_11_24
  exact ⟨s, fun t ht _ hl => (hu t ht hl.bddAbove_range).elim, fun h => hd ⟨0, h⟩⟩

abbrev VacuousZeroLimitCondition := exercise_2_11_7_c

end Bruckner.ElementaryRealAnalysis.Chapter02
