import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bornology.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-! §6.4.3. The enumeration at position `k` is the book's `q_{k+1}`.
The functions themselves are indexed by positive naturals: the family starts at `f 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped Topology

noncomputable section

def p383_l09 (F : Set (ℝ → ℝ)) : Prop :=
  ∀ x : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ F, |f x| ≤ M

abbrev PointwiseBoundedFamily := p383_l09

theorem p383_l10 (F : Set (ℝ → ℝ)) :
    PointwiseBoundedFamily F ↔
      ∀ x : ℝ, Bornology.IsBounded ((fun f : ℝ → ℝ => |f x|) '' F) := by
  constructor
  · intro h x
    obtain ⟨M, _, hM⟩ := h x
    refine isBounded_iff_bddBelow_bddAbove.mpr ⟨⟨0, ?_⟩, ⟨M, ?_⟩⟩
    · rintro _ ⟨f, _, rfl⟩
      exact abs_nonneg _
    · rintro _ ⟨f, hf, rfl⟩
      exact hM f hf
  · intro h x
    obtain ⟨M, hM⟩ := (h x).bddAbove
    exact ⟨max 0 M, le_max_left _ _, fun f hf =>
      (hM (mem_image_of_mem _ hf)).trans (le_max_right _ _)⟩

abbrev PointwiseBoundsByBoundedValueSets := p383_l10

def p383_l11 (F : Set (ℝ → ℝ)) (I : Set ℝ) : Prop :=
  ∃ M : ℝ, ∀ f ∈ F, ∀ x ∈ I, |f x| ≤ M

abbrev UniformlyBoundedFamilyOn := p383_l11

def example_6_12_function (q : ℕ ≃ ℚ) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℚ, (r : ℝ) = x then
    let k := q.symm h.choose
    if n ≤ k + 1 then (k : ℝ) + 1 else 0
  else 0

abbrev RationalTailHeight := example_6_12_function

theorem example_6_12_rational (q : ℕ ≃ ℚ) (n k : ℕ) :
    RationalTailHeight q n (q k) = if n ≤ k + 1 then (k : ℝ) + 1 else 0 := by
  classical
  have h : ∃ r : ℚ, (r : ℝ) = (q k : ℝ) := ⟨q k, rfl⟩
  have hr : h.choose = q k := Rat.cast_injective h.choose_spec
  simp only [RationalTailHeight, example_6_12_function, dif_pos h, hr, Equiv.symm_apply_apply]

abbrev RationalTailHeightAtEnumeration := example_6_12_rational

theorem example_6_12_irrational (q : ℕ ≃ ℚ) (n : ℕ) {x : ℝ}
    (hx : x ∉ range ((↑) : ℚ → ℝ)) : RationalTailHeight q n x = 0 := by
  classical
  change ¬ ∃ r : ℚ, (r : ℝ) = x at hx
  simp only [RationalTailHeight, example_6_12_function, dif_neg hx]

abbrev RationalTailHeightOffRationals := @example_6_12_irrational

theorem example_6_12_pointwise (q : ℕ ≃ ℚ) :
    PointwiseBoundedFamily (range fun n : ℕ => RationalTailHeight q (n + 1)) := by
  intro x
  by_cases hx : x ∈ range ((↑) : ℚ → ℝ)
  · obtain ⟨r, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := q.surjective r
    have hk : 0 ≤ (k : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    refine ⟨(k : ℝ) + 1, hk, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [example_6_12_rational]
    split
    · exact (abs_of_nonneg hk).le
    · rwa [abs_zero]
  · refine ⟨0, le_rfl, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [example_6_12_irrational q (n + 1) hx, abs_zero, le_refl]

abbrev RationalTailFamilyIsPointwiseBounded := example_6_12_pointwise

private theorem rationalTailHits (q : ℕ ≃ ℚ) (N : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ k ≥ N, (q k : ℝ) ∈ Ioo a b := by
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hf := (Finset.range N).finite_toSet.image (fun k => (q k : ℝ))
  obtain ⟨_, ⟨⟨r, rfl⟩, hn⟩, hr⟩ := (hd.sdiff_finite hf).exists_between hab
  obtain ⟨k, rfl⟩ := q.surjective r
  exact ⟨k, le_of_not_gt fun hk => hn ⟨k, Finset.mem_range.mpr hk, rfl⟩, hr⟩

theorem example_6_12_unbounded (q : ℕ ≃ ℚ) (n : ℕ) {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ x ∈ Ioo a b, M < RationalTailHeight q n x := by
  obtain ⟨m, hm⟩ := exists_nat_gt M
  obtain ⟨k, hk, hx⟩ := rationalTailHits q (max m n) hab
  have hn : n ≤ k + 1 := (le_max_right _ _).trans (hk.trans (Nat.le_succ k))
  refine ⟨(q k : ℝ), hx, ?_⟩
  rw [example_6_12_rational, if_pos hn]
  exact (hm.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hk))).trans (lt_add_one _)

abbrev EveryRationalTailExceedsAnyIntervalBound := @example_6_12_unbounded

theorem p383_l17 (q : ℕ ≃ ℚ) (n : ℕ) {I : Set ℝ} (hi : I.OrdConnected)
    (hne : I.Nontrivial) : ¬ GloballyBoundedOn (RationalTailHeight q n) I := by
  obtain ⟨a, ha, b, hb, hab⟩ := hne.exists_lt
  rintro ⟨M, hM⟩
  obtain ⟨x, hx, hgt⟩ := example_6_12_unbounded q n hab M
  exact hgt.not_ge ((le_abs_self _).trans (hM x (hi.out ha hb (Ioo_subset_Icc_self hx))))

abbrev RationalTailIsUnboundedOnEveryNontrivialInterval := @p383_l17

theorem example_6_12 :
    ∃ F : Set (ℝ → ℝ), PointwiseBoundedFamily F ∧ ¬ UniformlyBoundedFamilyOn F univ ∧
      ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ UniformlyBoundedFamilyOn F I := by
  let q := (Denumerable.eqv ℚ).symm
  let F := range fun n : ℕ => RationalTailHeight q (n + 1)
  have h (I : Set ℝ) (hi : I.OrdConnected) (hne : I.Nontrivial) :
      ¬ UniformlyBoundedFamilyOn F I := by
    rintro ⟨M, hM⟩
    exact p383_l17 q 1 hi hne ⟨M, hM (RationalTailHeight q 1) ⟨0, rfl⟩⟩
  exact ⟨F, example_6_12_pointwise q, h univ ordConnected_univ nontrivial_univ, h⟩

abbrev PointwiseBoundsNeedNotBeUniformEvenLocally := example_6_12

theorem p383_l20 (q : ℕ ≃ ℚ) (n : ℕ) (x : ℝ) : ¬ ContinuousAt (RationalTailHeight q n) x := by
  intro h
  have he : ∀ᶠ y in 𝓝 x, RationalTailHeight q n y < RationalTailHeight q n x + 1 :=
    h.tendsto.eventually_lt_const (lt_add_one _)
  obtain ⟨a, b, hx, hi⟩ := he.exists_Ioo_subset
  obtain ⟨y, hy, hgt⟩ := example_6_12_unbounded q n (hx.1.trans hx.2)
    (RationalTailHeight q n x + 1)
  exact hgt.not_ge (le_of_lt (hi hy))

abbrev RationalTailHeightsAreEverywhereDiscontinuous := p383_l20

theorem p383_l21 {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    GloballyBoundedOn f (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.abs
  exact ⟨M, fun _ hx => hM (mem_image_of_mem _ hx)⟩

abbrev ContinuousMembersAreIndividuallyBoundedOnClosedIntervals := @p383_l21

theorem p383_l28 {F : Set (ℝ → ℝ)} (hb : PointwiseBoundedFamily F) :
    (⋃ n : ℕ, {x : ℝ | ∀ f ∈ F, |f x| ≤ (n : ℝ) + 1}) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨M, _, hM⟩ := hb x
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact mem_iUnion.mpr ⟨n, fun f hf => (hM f hf).trans (hn.trans (lt_add_one _)).le⟩

abbrev CommonIntegerSublevelsCoverTheLine := @p383_l28

theorem p383_l30 {f : ℝ → ℝ} (hf : Continuous f) (M : ℝ) :
    IsClosed {x : ℝ | |f x| ≤ M} :=
  isClosed_le hf.abs continuous_const

abbrev ContinuousAbsoluteSublevelIsClosed := @p383_l30

theorem p384_l05 {F : Set (ℝ → ℝ)} (hc : ∀ f ∈ F, Continuous f) (M : ℝ) :
    {x : ℝ | ∀ f ∈ F, |f x| ≤ M} = (⋂ f ∈ F, {x : ℝ | |f x| ≤ M}) ∧
    IsClosed {x : ℝ | ∀ f ∈ F, |f x| ≤ M} := by
  have he : {x : ℝ | ∀ f ∈ F, |f x| ≤ M} = (⋂ f ∈ F, {x : ℝ | |f x| ≤ M}) := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
  refine ⟨he, ?_⟩
  rw [he]
  exact isClosed_biInter fun f hf => p383_l30 (hc f hf) M

abbrev CommonSublevelsAreClosedIntersections := @p384_l05

theorem p384_l11 {A : ℕ → Set ℝ} (hc : ∀ n, IsClosed (A n)) (hu : (⋃ n, A n) = univ) :
    ∃ n a b, a < b ∧ Ioo a b ⊆ closure (A n) ∧ Ioo a b ⊆ A n := by
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨a, b, hab, hi⟩ := isOpen_interior.exists_Ioo_subset hn
  have hs := hi.trans interior_subset
  exact ⟨n, a, b, hab, hs.trans subset_closure, hs⟩

abbrev ClosedCoverMemberContainsAnOpenInterval := @p384_l11

theorem theorem_6_13 {F : Set (ℝ → ℝ)} (hc : ∀ f ∈ F, Continuous f)
    (hb : ∀ x : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ f ∈ F, |f x| ≤ M) :
    ∃ a b : ℝ, a < b ∧ ∃ M : ℝ, 0 < M ∧ ∀ f ∈ F, ∀ x ∈ Ioo a b, |f x| ≤ M := by
  have hp : PointwiseBoundedFamily F := by
    intro x
    obtain ⟨M, hM, hf⟩ := hb x
    exact ⟨M, hM.le, hf⟩
  obtain ⟨n, a, b, hab, _, hi⟩ := p384_l11
    (fun n => (p384_l05 hc ((n : ℝ) + 1)).2) (p383_l28 hp)
  exact ⟨a, b, hab, (n : ℝ) + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one,
    fun f hf _ hx => hi hx f hf⟩

abbrev ContinuousPointwiseBoundedFamilyHasUniformIntervalBound := @theorem_6_13

theorem p383_l22 {F : Set (ℝ → ℝ)} (hc : ∀ f ∈ F, Continuous f)
    (hb : PointwiseBoundedFamily F) :
    ∃ a b : ℝ, a < b ∧ UniformlyBoundedFamilyOn F (Ioo a b) := by
  have hp (x : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ f ∈ F, |f x| ≤ M := by
    obtain ⟨M, hM, hf⟩ := hb x
    exact ⟨M + 1, add_pos_of_nonneg_of_pos hM zero_lt_one,
      fun f h => (hf f h).trans (lt_add_one M).le⟩
  obtain ⟨a, b, hab, M, _, hM⟩ := theorem_6_13 hc hp
  exact ⟨a, b, hab, M, hM⟩

abbrev PointwiseBoundsAllowZeroBeforeLocalUniformBound := @p383_l22

end

end Bruckner.ElementaryRealAnalysis.Chapter06
