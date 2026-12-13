import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Choose
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-! §4.2, Exercises 14–25. The inverse construction used for the examples
keeps a closed countable set inside a prescribed open set. This lets the
finite ranks in Exercise 24(e) coexist in disjoint intervals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

abbrev exercise_4_2_24_definition (E : Set ℝ) := derivedSet E

abbrev DerivedSetOfRealPoints := exercise_4_2_24_definition

private theorem finiteDerivedEmpty {E : Set ℝ} (hE : E.Finite) : derivedSet E = ∅ := by
  exact eq_empty_of_forall_notMem fun _ hx => Set.Infinite.of_accPt (mem_derivedSet.mp hx) hE

/-- For each enumerated point `f i`, add an array of points approaching it.
The error tends to zero with the sum of the two indices, so a neighborhood
separated from the original set can meet only a finite corner of the array. -/
private theorem addApproachingPoints {K U : Set ℝ} (hne : K.Nonempty) (hc : K.Countable)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ F : Set ℝ, F.Nonempty ∧ F.Countable ∧ IsClosed F ∧ F ⊆ U ∧ derivedSet F = K := by
  obtain ⟨f, hf⟩ := hc.exists_eq_range hne
  have hmem (i : ℕ) : f i ∈ K := by
    rw [hf]
    exact mem_range_self i
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (p : ℕ × ℕ) :
      ∃ y ∈ Metric.ball (f p.1) (δ (p.1 + p.2)) ∩ U, y ≠ f p.1 := by
    exact accPt_iff_nhds.mp (hU.preperfect _ (hKU (hmem p.1))) _
      (Metric.ball_mem_nhds _ (by unfold δ; positivity))
  choose g hg hne' using pick
  have bound (p : ℕ × ℕ) : dist (g p) (f p.1) < δ (p.1 + p.2) :=
    Metric.mem_ball.mp (hg p).1
  have hD : derivedSet (range g) = K := by
    apply Subset.antisymm
    · intro x hx
      by_contra hnot
      obtain ⟨r, hr, hball⟩ :=
        Metric.mem_nhds_iff.mp (hK.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hnot))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds (half_pos hr)))
      apply Set.Infinite.of_accPt
        ((mem_derivedSet.mp hx).nhds_inter (Metric.ball_mem_nhds x (half_pos hr)))
      apply (((finite_lt_nat N).prod (finite_lt_nat N)).image g).subset
      rintro _ ⟨hy, ⟨p, rfl⟩⟩
      have hsum : p.1 + p.2 < N := by
        apply lt_of_not_ge
        intro hge
        have h₁ : dist (f p.1) (g p) < r / 2 := by
          rw [dist_comm]
          exact (bound p).trans (hN _ hge)
        have h₂ : dist (g p) x < r / 2 := Metric.mem_ball.mp hy
        have h₃ : dist (f p.1) x < r :=
          (dist_triangle _ (g p) _).trans_lt (by linarith)
        exact hball (Metric.mem_ball.mpr h₃) (hmem p.1)
      exact ⟨p, ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hsum,
        lt_of_le_of_lt (Nat.le_add_left _ _) hsum⟩, rfl⟩
    · intro x hx
      rw [hf] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [mem_derivedSet, accPt_iff_nhds]
      intro V hV
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds hr))
      have hlt : dist (g (i, N)) (f i) < r :=
        (bound (i, N)).trans (hN (i + N) (Nat.le_add_left _ _))
      exact ⟨g (i, N), ⟨hball (Metric.mem_ball.mpr hlt), mem_range_self _⟩, hne' _⟩
  have heq : derivedSet (K ∪ range g) = K := by
    rw [derivedSet_union, hD, union_eq_self_of_subset_left
      ((isClosed_iff_derivedSet_subset K).mp hK)]
  refine ⟨K ∪ range g, hne.mono subset_union_left, hc.union (countable_range g),
    (isClosed_iff_derivedSet_subset _).mpr ?_, union_subset hKU ?_, heq⟩
  · rw [heq]
    exact subset_union_left
  · exact range_subset_iff.mpr fun p => (hg p).2

private theorem lateTerm {u : ℕ → ℝ} {x : ℝ} (hx : x ∈ derivedSet (range u))
    {U : Set ℝ} (hU : U ∈ 𝓝 x) (N : ℕ) (a : ℝ) :
    ∃ n ≥ N, u n ∈ U ∧ u n ≠ a := by
  by_contra h
  apply Set.Infinite.of_accPt ((mem_derivedSet.mp hx).nhds_inter hU)
  apply (((finite_lt_nat N).image u).insert a).subset
  rintro _ ⟨hu, ⟨n, rfl⟩⟩
  by_cases he : u n = a
  · exact Or.inl he
  · exact Or.inr ⟨n, lt_of_not_ge fun hn => h ⟨n, hn, hu, he⟩, rfl⟩

theorem exercise_4_2_14 : ∃ E : Set ℝ, derivedSet E = CountingPoints := by
  have hc : IsClosed CountingPoints := by
    apply (isClosed_iff_derivedSet_subset _).mpr
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt x
    obtain ⟨n, hn, hu, _⟩ := lateTerm (u := fun i : ℕ => (i : ℝ) + 1) hx
      (Iio_mem_nhds (lt_add_one x)) N x
    change (n : ℝ) + 1 < x + 1 at hu
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  obtain ⟨E, _, _, _, _, hE⟩ := addApproachingPoints
    (K := CountingPoints) ⟨_, mem_range_self 0⟩ (countable_range _) hc isOpen_univ
    (subset_univ _)
  exact ⟨E, hE⟩

abbrev CountingNumbersAsDerivedSet := exercise_4_2_14

theorem exercise_4_2_15 : ¬ ∃ E : Set ℝ, derivedSet E = Ioo 0 1 := by
  rintro ⟨E, hE⟩
  have hc := (isClosed_derivedSet E).closure_eq
  rw [hE, closure_Ioo zero_ne_one] at hc
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [hc] at hz
  exact lt_irrefl _ hz.1

abbrev OpenUnitIntervalNotDerived := exercise_4_2_15

theorem exercise_4_2_16 : ¬ ∃ E : Set ℝ, derivedSet E = RationalPoints := by
  rintro ⟨E, hE⟩
  have hc := (isClosed_derivedSet E).closure_eq
  rw [hE] at hc
  have hπ : Real.pi ∈ closure RationalPoints := Chapter01.theorem_1_15 Real.pi
  rw [hc] at hπ
  exact Chapter01.p042_l12 hπ

abbrev RationalsNotDerived := exercise_4_2_16

theorem exercise_4_2_17 :
    ∃ E : Set ℝ, derivedSet E = {0} ∪ range (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : IsClosed ({0} ∪ range u : Set ℝ) := by
    rw [singleton_union]
    exact hu.isCompact_insert_range.isClosed
  obtain ⟨E, _, _, _, _, hE⟩ := addApproachingPoints
    ⟨0, Or.inl rfl⟩ ((countable_singleton 0).union (countable_range u)) hc
    isOpen_univ (subset_univ _)
  exact ⟨E, hE⟩

abbrev ReciprocalsWithZeroAsDerivedSet := exercise_4_2_17

theorem exercise_4_2_18 (E : Set ℝ) (x : ℝ) :
    x ∈ derivedSet E ↔ ∀ ε : ℝ, 0 < ε → (E ∩ Ioo (x - ε) (x + ε)).Nontrivial := by
  constructor
  · intro hx ε hε
    rw [inter_comm]
    exact ((definition_4_5 E x).mp hx ε hε).nontrivial
  · intro h
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Real.ball_eq_Ioo] at hsub
    obtain ⟨y, hy, hne⟩ := (h ε hε).exists_ne x
    exact ⟨y, ⟨hsub hy.2, hy.1⟩, hne⟩

abbrev AccumulationByTwoDistinctPoints := exercise_4_2_18

/-- The precise obstruction is an eventually constant sequence, not merely
an occurrence of the limit among the terms. -/
theorem exercise_4_2_19_iff (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L)) :
    derivedSet (range u) = {L} ↔ ¬ (∀ᶠ n in atTop, u n = L) := by
  constructor
  · intro heq he
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    have hx : L ∈ derivedSet (range u) := by
      rw [heq]
      exact mem_singleton L
    obtain ⟨n, hn, _, hne⟩ := lateTerm hx univ_mem N L
    exact hne (hN n hn)
  · intro hne
    apply Subset.antisymm
    · intro y hy
      apply mem_singleton_iff.mpr
      by_contra h
      obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds h
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_mem hV)
      obtain ⟨n, hn, hnU, _⟩ := lateTerm hy hU N L
      exact Set.disjoint_left.mp hd hnU (hN n hn)
    · rw [singleton_subset_iff, mem_derivedSet, accPt_iff_nhds]
      intro U hU
      by_contra h
      apply hne
      filter_upwards [hu.eventually_mem hU] with n hn
      exact Classical.byContradiction fun he => h ⟨u n, ⟨hn, mem_range_self n⟩, he⟩

abbrev UniqueAccumulationIffNotEventuallyConstant := exercise_4_2_19_iff

theorem exercise_4_2_19 (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L))
    (hne : ∀ n, u n ≠ L) : derivedSet (range u) = {L} := by
  apply (exercise_4_2_19_iff u L hu).mpr
  intro he
  obtain ⟨n, hn⟩ := he.exists
  exact hne n hn

abbrev LimitAloneAccumulatesWhenTermsAvoidIt := exercise_4_2_19

theorem exercise_4_2_19_constant (L : ℝ) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 L) ∧ (∀ n, u n = L) ∧ derivedSet (range u) = ∅ := by
  refine ⟨fun _ => L, tendsto_const_nhds, fun _ => rfl, ?_⟩
  rw [range_const]
  exact finiteDerivedEmpty (finite_singleton _)

abbrev ConstantSequenceHasNoAccumulation := exercise_4_2_19_constant

theorem exercise_4_2_20 (E : Set ℝ) (u : ℕ → ℝ) (x : ℝ) (hE : ∀ n, u n ∈ E)
    (hinj : Function.Injective u) (hu : Tendsto u atTop (𝓝 x)) : x ∈ derivedSet E := by
  have heq : derivedSet (range u) = {x} := by
    apply (exercise_4_2_19_iff u x hu).mpr
    intro he
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    exact (Nat.ne_of_lt (Nat.lt_succ_self N))
      (hinj ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ _)).symm))
  apply derivedSet_mono (range u) E (range_subset_iff.mpr hE)
  rw [heq]
  exact mem_singleton x

abbrev LimitOfDistinctMembersAccumulates := exercise_4_2_20

theorem exercise_4_2_21 (E : Set ℝ) (u : ℕ → ℝ) (x : ℝ) (hu : Tendsto u atTop (𝓝 x))
    (hx : x ∈ interior E) : ∃ N, ∀ n ≥ N, u n ∈ E := by
  exact eventually_atTop.mp (hu.eventually_mem (mem_interior_iff_mem_nhds.mp hx))

abbrev InteriorLimitForcesEventualMembership := exercise_4_2_21

theorem exercise_4_2_22 (E : Set ℝ) (u : ℕ → ℝ) (x : ℝ) (hE : ∀ n, u n ∈ E)
    (hu : Tendsto u atTop (𝓝 x)) (hx : x ∈ E \ derivedSet E) :
    ∃ N, ∀ n ≥ N, u n = x := by
  apply eventually_atTop.mp
  by_contra h
  apply hx.2
  apply derivedSet_mono (range u) E (range_subset_iff.mpr hE)
  rw [(exercise_4_2_19_iff u x hu).mpr h]
  exact mem_singleton x

abbrev IsolatedLimitForcesEventualEquality := exercise_4_2_22

/-- `u 0` is the book's first term. With `n + 1` as the positive index in
the parity hypotheses, the two positions become `2*n + 1` and `2*n + 2`. -/
theorem exercise_4_2_23 (E : Set ℝ) (u : ℕ → ℝ) (x : ℝ) (_hinj : Function.Injective u)
    (hu : Tendsto u atTop (𝓝 x)) (he : ∀ n, u (2 * n + 1) ∈ E)
    (ho : ∀ n, u (2 * n + 2) ∉ E) : x ∈ frontier E := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · apply mem_closure_iff.mpr
    intro U hU hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_mem (hU.mem_nhds hx))
    exact ⟨_, hN (2 * N + 1) (by omega), he N⟩
  · apply mem_closure_iff.mpr
    intro U hU hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_mem (hU.mem_nhds hx))
    exact ⟨_, hN (2 * N + 2) (by omega), ho N⟩

abbrev AlternatingMembershipForcesBoundaryLimit := exercise_4_2_23

theorem exercise_4_2_24_a : ∃ E : Set ℝ, E.Nonempty ∧ derivedSet E = E := by
  exact ⟨univ, univ_nonempty,
    (perfect_iff_eq_derivedSet.mp (PerfectSpace.univ_perfect ℝ)).symm⟩

abbrev NonemptySetEqualToItsDerivative := exercise_4_2_24_a

theorem exercise_4_2_24_b : ∃ E : Set ℝ, E.Nonempty ∧ derivedSet E = ∅ := by
  exact ⟨{0}, singleton_nonempty _, finiteDerivedEmpty (finite_singleton _)⟩

abbrev NonemptySetWithEmptyDerivative := exercise_4_2_24_b

theorem exercise_4_2_24_c :
    ∃ E : Set ℝ, E.Nonempty ∧ (derivedSet E).Nonempty ∧ derivedSet (derivedSet E) = ∅ := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he : derivedSet (range u) = {0} :=
    exercise_4_2_19 u 0 tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by
      unfold u
      positivity)
  refine ⟨range u, range_nonempty u, ?_⟩
  rw [he]
  exact ⟨singleton_nonempty _, finiteDerivedEmpty (finite_singleton _)⟩

abbrev SecondDerivativeFirstEmpty := exercise_4_2_24_c

theorem exercise_4_2_24_d :
    ∃ E : Set ℝ, E.Nonempty ∧ (derivedSet E).Nonempty ∧ (derivedSet (derivedSet E)).Nonempty ∧
      derivedSet (derivedSet (derivedSet E)) = ∅ := by
  obtain ⟨E, he⟩ := exercise_4_2_17
  have hE : (derivedSet E).Nonempty := by
    rw [he]
    exact ⟨0, Or.inl rfl⟩
  obtain ⟨x, hx⟩ := hE
  have hn := (Set.Infinite.of_accPt (mem_derivedSet.mp hx)).nonempty
  refine ⟨E, hn, ⟨x, hx⟩, ?_⟩
  have hlim := exercise_4_2_19 (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity)
  rw [he, derivedSet_union, finiteDerivedEmpty (finite_singleton _), empty_union, hlim]
  exact ⟨singleton_nonempty _, finiteDerivedEmpty (finite_singleton _)⟩

abbrev ThirdDerivativeFirstEmpty := exercise_4_2_24_d

private theorem finiteRankIn {U : Set ℝ} {x : ℝ} (hU : IsOpen U) (hx : x ∈ U) (n : ℕ) :
    ∃ F : Set ℝ, F.Nonempty ∧ F.Countable ∧ IsClosed F ∧ F ⊆ U ∧
      derivedSet^[n] F = {x} := by
  induction n with
  | zero =>
    exact ⟨{x}, singleton_nonempty _, countable_singleton _, isClosed_singleton,
      singleton_subset_iff.mpr hx, rfl⟩
  | succ n ih =>
    obtain ⟨K, hn, hc, hK, hsub, htop⟩ := ih
    obtain ⟨F, hne, hcount, hF, hFU, heq⟩ := addApproachingPoints hn hc hK hU hsub
    refine ⟨F, hne, hcount, hF, hFU, ?_⟩
    rw [Function.iterate_succ_apply, heq, htop]

/-- Membership in any finite derivative depends only on the original
set near the point under consideration. -/
private theorem localDerivatives {A B U : Set ℝ} (hU : IsOpen U)
    (hab : ∀ y ∈ U, y ∈ A ↔ y ∈ B) (n : ℕ) :
    ∀ y ∈ U, y ∈ derivedSet^[n] A ↔ y ∈ derivedSet^[n] B := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    constructor
    · intro ha
      apply derivedSet_mono (U ∩ derivedSet^[n] A) (derivedSet^[n] B)
        (fun z hz => (ih z hz.1).mp hz.2)
      exact mem_derivedSet.mpr ((mem_derivedSet.mp ha).nhds_inter (hU.mem_nhds hy))
    · intro hb
      apply derivedSet_mono (U ∩ derivedSet^[n] B) (derivedSet^[n] A)
        (fun z hz => (ih z hz.1).mpr hz.2)
      exact mem_derivedSet.mpr ((mem_derivedSet.mp hb).nhds_inter (hU.mem_nhds hy))

/-- The midpoint of the `m`th interval survives exactly through stage `m`.
In fact even the original set (stage zero) differs from every later stage. -/
theorem exercise_4_2_24_e :
    ∃ E : Set ℝ, E.Nonempty ∧ Function.Injective (fun n : ℕ => derivedSet^[n] E) := by
  let U (n : ℕ) := Ioo (n : ℝ) ((n : ℝ) + 1)
  let p (n : ℕ) : ℝ := (n : ℝ) + 1 / 2
  have hopen (n : ℕ) : IsOpen (U n) := isOpen_Ioo
  have hp (n : ℕ) : p n ∈ U n := by
    unfold U p
    exact ⟨by linarith, by linarith⟩
  choose F hne _hc _hclosed hsub htop using fun n => finiteRankIn (hopen n) (hp n) n
  let E := ⋃ n, F n
  have agrees (m : ℕ) : ∀ y ∈ U m, y ∈ E ↔ y ∈ F m := by
    intro y hy
    refine ⟨fun he => ?_, fun hf => mem_iUnion.mpr ⟨m, hf⟩⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    have hny := hsub n hn
    rcases lt_trichotomy m n with h | rfl | h
    · have hh : (m : ℝ) + 1 ≤ n := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt h)
      linarith [hy.2, hny.1]
    · exact hn
    · have hh : (n : ℝ) + 1 ≤ m := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt h)
      linarith [hy.1, hny.2]
  have distinct (m n : ℕ) (hmn : m < n) : derivedSet^[m] E ≠ derivedSet^[n] E := by
    have loc := localDerivatives (hopen m) (agrees m)
    have hm : p m ∈ derivedSet^[m] E := by
      rw [loc m _ (hp m), htop m]
      exact mem_singleton _
    have hn : derivedSet^[n] (F m) = ∅ := by
      rw [← Nat.sub_add_cancel (show m + 1 ≤ n from hmn), Function.iterate_add_apply,
        Function.iterate_succ_apply', htop m, finiteDerivedEmpty (finite_singleton _)]
      exact Function.iterate_fixed (finiteDerivedEmpty finite_empty) _
    intro heq
    rw [heq, loc n _ (hp m), hn] at hm
    exact notMem_empty _ hm
  refine ⟨E, (hne 0).mono (subset_iUnion F 0), ?_⟩
  intro m n hmn
  rcases lt_trichotomy m n with h | h | h
  · exact (distinct m n h hmn).elim
  · exact h
  · exact (distinct n m h hmn.symm).elim

abbrev AllFiniteDerivativesDistinct := exercise_4_2_24_e

theorem exercise_4_2_24_f :
    ∃ E : Set ℝ, E.Nonempty ∧ derivedSet (E ∪ derivedSet E) ≠ E ∪ derivedSet E := by
  obtain ⟨E, hn, he⟩ := exercise_4_2_24_b
  refine ⟨E, hn, ?_⟩
  rw [he, union_empty, he]
  exact Ne.symm hn.ne_empty

abbrev AdjoiningAccumulationPointsNeedNotGivePerfectSet := exercise_4_2_24_f

/-- Note 73's least index exists for any choice of neighborhoods, including
arbitrary isolating intervals. Index zero denotes the first rational. -/
theorem note_73 (E : Set ℝ) (q : ℕ → ℚ) (hq : Function.Surjective q)
    (U : ↥(E \ derivedSet E) → Set ℝ) (hU : ∀ x, U x ∈ 𝓝 x.1) :
    ∃ k : ↥(E \ derivedSet E) → ℕ, ∀ x, IsLeast {n : ℕ | (q n : ℝ) ∈ U x} (k x) := by
  classical
  have hits (x : ↥(E \ derivedSet E)) : ∃ n : ℕ, (q n : ℝ) ∈ U x := by
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hU x)
    rw [Real.ball_eq_Ioo] at hsub
    obtain ⟨a, ha⟩ := exists_rat_btwn (show x.1 - d < x.1 + d by linarith)
    obtain ⟨n, hn⟩ := hq a
    exact ⟨n, by rw [hn]; exact hsub ha⟩
  exact ⟨fun x => Nat.find (hits x), fun x =>
    ⟨Nat.find_spec (hits x), fun _ hn => Nat.find_min' (hits x) hn⟩⟩

abbrev FirstRationalInChosenNeighborhoods := note_73

/-- Note 73: merely isolating each point does not ensure distinct least
indices. The first rational is in both of these open intervals. -/
theorem note_73_overlap (q : ℕ → ℚ) :
    ∃ x y : ℝ, x ≠ y ∧ ∀ z ∈ ({x, y} : Set ℝ),
      z ∈ ({x, y} : Set ℝ) \ derivedSet {x, y} ∧
      Ioo (z - 2) (z + 2) ∩ {x, y} = {z} ∧
      IsLeast {n : ℕ | (q n : ℝ) ∈ Ioo (z - 2) (z + 2)} 0 := by
  let a : ℝ := q 0
  refine ⟨a - 1, a + 1, by linarith, ?_⟩
  intro z hz
  have he : derivedSet ({a - 1, a + 1} : Set ℝ) = ∅ :=
    finiteDerivedEmpty ((finite_singleton _).insert _)
  refine ⟨⟨hz, by rw [he]; exact notMem_empty z⟩, ?_, ?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨by linarith, by linarith⟩, hz⟩)
    rintro w ⟨⟨hl, hr⟩, hw⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hz hw ⊢
    rcases hz with hz | hz <;> rcases hw with hw | hw <;> linarith
  · refine ⟨?_, fun n _ => Nat.zero_le n⟩
    change a ∈ Ioo (z - 2) (z + 2)
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hz | hz <;> constructor <;> linarith

abbrev OverlappingIsolatingIntervalsCanShareFirstRational := note_73_overlap

/-- Note 73 with the interval choice made explicit. Use half an isolating
radius at every point. A common rational would make the distance between
the two points strictly smaller than the mean of their original radii,
although that distance is at least each original radius. The first rational
in the enumeration is `q 0`, and `k x` records the zero-based index. -/
theorem note_73_shrunk (E : Set ℝ) (q : ℕ → ℚ) (hq : Function.Surjective q) :
    ∃ (r : ↥(E \ derivedSet E) → ℝ) (k : ↥(E \ derivedSet E) → ℕ),
      (∀ x, 0 < r x ∧ Ioo (x.1 - r x) (x.1 + r x) ∩ E = {x.1} ∧
        IsLeast {n : ℕ | (q n : ℝ) ∈ Ioo (x.1 - r x) (x.1 + r x)} (k x)) ∧
      Function.Injective k := by
  classical
  let S := E \ derivedSet E
  have sep (x : S) : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ E, y ≠ x.1 → d ≤ dist y x.1 := by
    have h : ¬ ∀ U ∈ 𝓝 x.1, ∃ y ∈ U ∩ E, y ≠ x.1 :=
      fun h => x.property.2 (mem_derivedSet.mpr (accPt_iff_nhds.mpr h))
    obtain ⟨U, hU⟩ := not_forall.mp h
    obtain ⟨hu, hnot⟩ := Classical.not_imp.mp hU
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨d, hd, fun y hy hne => le_of_not_gt fun hlt =>
      hnot ⟨y, ⟨hsub (Metric.mem_ball.mpr hlt), hy⟩, hne⟩⟩
  choose d hd hsep using sep
  obtain ⟨k, hleast⟩ := note_73 E q hq (fun x => Metric.ball x.1 (d x / 2))
    (fun x => Metric.ball_mem_nhds _ (half_pos (hd x)))
  have hk (x : S) : dist (q (k x) : ℝ) x.1 < d x / 2 :=
    Metric.mem_ball.mp (hleast x).1
  refine ⟨fun x => d x / 2, k, ?_, ?_⟩
  · intro x
    rw [← Real.ball_eq_Ioo]
    refine ⟨half_pos (hd x), ?_, hleast x⟩
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨Metric.mem_ball_self (half_pos (hd x)), x.property.1⟩)
    rintro y ⟨hy, hyE⟩
    apply mem_singleton_iff.mpr
    by_contra hne
    exact (not_lt_of_ge (hsep x y hyE hne))
      ((Metric.mem_ball.mp hy).trans (half_lt_self (hd x)))
  · intro x y he
    apply Subtype.ext
    by_contra hne
    have hx := hk x
    rw [he] at hx
    have hy := hk y
    have h₁ := hsep x y.1 y.property.1 (Ne.symm hne)
    have h₂ := hsep y x.1 x.property.1 hne
    rw [dist_comm x.1 y.1] at h₂
    have ht := dist_triangle y.1 (q (k y) : ℝ) x.1
    rw [dist_comm y.1 (q (k y) : ℝ)] at ht
    linarith

abbrev LeastRationalIndexAfterShrinkingIntervals := note_73_shrunk

theorem exercise_4_2_25 (E : Set ℝ) : (E \ derivedSet E).Countable := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  obtain ⟨_, k, _, hinj⟩ := note_73_shrunk E q hq
  exact Set.countable_iff_exists_injective.mpr ⟨k, hinj⟩

abbrev IsolatedRealPointsAreCountable := exercise_4_2_25

end

end Bruckner.ElementaryRealAnalysis.Chapter04
