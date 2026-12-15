import Bartle.RealAnalysis.Chapter02.Field
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! §2.3. Bounds as sets; extremal bounds as predicates, not default values. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem p047_l03 : Nonempty (Field ℚ) ∧ IsStrictOrderedRing ℚ ∧
    ∃ S : Set ℚ, S.Nonempty ∧ BddAbove S ∧ ¬ ∃ u, IsLUB S u := by
  let S := {q : ℚ | (q : ℝ) < Real.sqrt 2}
  obtain ⟨b,hb⟩ := exists_rat_gt (Real.sqrt 2)
  refine ⟨p036_l49,inferInstance,S,exists_rat_lt (Real.sqrt 2),⟨b,?_⟩,?_⟩
  · intro x hx
    exact_mod_cast ((show (x : ℝ) < Real.sqrt 2 from hx).trans hb).le
  · rintro ⟨u,hu⟩
    rcases lt_trichotomy (u : ℝ) (Real.sqrt 2) with h|h|h
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      exact hq.not_ge (by exact_mod_cast (hu.1 (show q ∈ S from hq')))
    · exact irrational_sqrt_two ⟨u,h⟩
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      have huq : u ≤ q := hu.2 (by
        intro x hx
        exact_mod_cast ((show (x : ℝ) < Real.sqrt 2 from hx).trans hq).le)
      exact hq'.not_ge (by exact_mod_cast huq)

abbrev definition_2_3_1_a (S : Set ℝ) := upperBounds S

abbrev definition_2_3_1_a_bounded (S : Set ℝ) := BddAbove S

abbrev definition_2_3_1_b (S : Set ℝ) := lowerBounds S

abbrev definition_2_3_1_b_bounded (S : Set ℝ) := BddBelow S

def definition_2_3_1_c (S : Set ℝ) := BddAbove S ∧ BddBelow S

abbrev definition_2_3_1_c_unbounded (S : Set ℝ) := ¬ definition_2_3_1_c S

theorem p047_l33 : upperBounds (Iio (2 : ℝ)) = Ici 2 ∧ ¬ BddBelow (Iio (2 : ℝ)) ∧
    definition_2_3_1_c_unbounded (Iio 2) := by
  have h : ¬ BddBelow (Iio (2 : ℝ)) := by
    rintro ⟨a,ha⟩
    have k := ha (show min a 2-1 ∈ Iio (2 : ℝ) from by
      rw [mem_Iio]; linarith [min_le_right a 2])
    linarith [min_le_left a 2]
  exact ⟨isLUB_Iio.upperBounds_eq,h,fun k => h k.2⟩

theorem p047_l37 (S : Set ℝ) (a : ℝ) :
    (a ∈ upperBounds S → (∀ n : ℕ, a+n ∈ upperBounds S) ∧ (upperBounds S).Infinite) ∧
    (a ∈ lowerBounds S → (∀ n : ℕ, a-n ∈ lowerBounds S) ∧ (lowerBounds S).Infinite) := by
  constructor
  · intro h
    have k (n : ℕ) : a+n ∈ upperBounds S :=
      fun _ hx => (h hx).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    exact ⟨k,(infinite_range_of_injective (f := fun n : ℕ => a+n)
      (by intro m n e; exact_mod_cast add_left_cancel e)).mono (range_subset_iff.mpr k)⟩
  · intro h
    have k (n : ℕ) : a-n ∈ lowerBounds S :=
      fun _ hx => (sub_le_self _ (Nat.cast_nonneg n)).trans (h hx)
    exact ⟨k,(infinite_range_of_injective (f := fun n : ℕ => a-n)
      (by intro m n e; exact_mod_cast (show (m : ℝ) = n by linarith))).mono (range_subset_iff.mpr k)⟩

theorem figure_2_3_1 (S : Set ℝ) (l u : ℝ) (hl : IsGLB S l) (hu : IsLUB S u) :
    lowerBounds S = Iic l ∧ upperBounds S = Ici u ∧ S ⊆ Icc l u :=
  ⟨hl.lowerBounds_eq,hu.upperBounds_eq,fun _ hx => ⟨hl.1 hx,hu.1 hx⟩⟩

abbrev definition_2_3_2_a (S : Set ℝ) (u : ℝ) := IsLUB S u

abbrev definition_2_3_2_b (S : Set ℝ) (l : ℝ) := IsGLB S l

theorem p048_l09 (S : Set ℝ) (a b : ℝ) :
    (IsLUB S a → IsLUB S b → a = b) ∧ (IsGLB S a → IsGLB S b → a = b) :=
  ⟨IsLUB.unique,IsGLB.unique⟩

theorem p048_l20 (S : Set ℝ) (h : S.Nonempty) (a : ℝ) (ha : a ∈ upperBounds S) :
    sSup S ≤ a := csSup_le h (fun _ hx => ha hx)

theorem p048_l23 :
    (IsLUB {(0 : ℝ)} 0 ∧ IsGLB {(0 : ℝ)} 0) ∧
    (IsLUB (Iio (2 : ℝ)) 2 ∧ ¬ ∃ w, IsGLB (Iio (2 : ℝ)) w) ∧
    (IsGLB (Ici (0 : ℝ)) 0 ∧ ¬ ∃ u, IsLUB (Ici (0 : ℝ)) u) ∧
    (¬ ∃ w : ℝ, IsGLB univ w) ∧ ¬ ∃ u : ℝ, IsLUB univ u := by
  refine ⟨⟨isLUB_singleton,isGLB_singleton⟩,⟨isLUB_Iio,fun ⟨_,h⟩ => p047_l33.2.1 h.bddBelow⟩,
    ⟨isGLB_Ici,?_⟩,fun ⟨_,h⟩ => not_bddBelow_univ h.bddBelow,
    fun ⟨_,h⟩ => not_bddAbove_univ h.bddAbove⟩
  rintro ⟨u,h⟩
  have k := h.1 (show max u 0+1 ∈ Ici (0 : ℝ) by rw [mem_Ici]; linarith [le_max_right u 0])
  linarith [le_max_left u 0]

theorem p048_l41 (S : Set ℝ) (u : ℝ) : u ∈ upperBounds S ↔ ∀ s ∈ S, s ≤ u :=
  ⟨fun h _ hs => h hs,fun h _ => h _⟩

theorem p048_l44 (S : Set ℝ) (u : ℝ) :
    ((∀ v ∈ upperBounds S, u ≤ v) ↔ ∀ z < u, z ∉ upperBounds S) ∧
    ((∀ z < u, z ∉ upperBounds S) ↔ ∀ z < u, ∃ s ∈ S, z < s) ∧
    ((∀ z < u, ∃ s ∈ S, z < s) ↔ ∀ ε > 0, ∃ s ∈ S, u-ε < s) := by
  refine ⟨⟨fun h z hz k => hz.not_ge (h z k),fun h v hv => le_of_not_gt fun k => h v k hv⟩,
    ?_,⟨fun h ε he => h _ (sub_lt_self _ he),?_⟩⟩
  · simp only [p048_l41,not_forall,not_le,exists_prop]
  · intro h z hz
    simpa using h (u-z) (sub_pos.mpr hz)

theorem lemma_2_3_3 (S : Set ℝ) (u : ℝ) :
    IsLUB S u ↔ (∀ s ∈ S, s ≤ u) ∧ ∀ v < u, ∃ s ∈ S, v < s := by
  constructor
  · exact fun h => ⟨(p048_l41 S u).mp h.1,fun _ => (lt_isLUB_iff h).mp⟩
  · rintro ⟨hu,h⟩
    refine ⟨(p048_l41 S u).mpr hu,?_⟩
    intro v hv
    by_contra! k
    obtain ⟨s,hs,e⟩ := h v k
    exact e.not_ge (hv hs)

theorem lemma_2_3_4 (S : Set ℝ) (u : ℝ) (h : u ∈ upperBounds S) :
    IsLUB S u ↔ ∀ ε > 0, ∃ s ∈ S, u-ε < s := by
  rw [lemma_2_3_3, and_iff_right ((p048_l41 _ _).mp h)]
  exact (p048_l44 S u).2.2

theorem figure_2_3_2 (S : Set ℝ) (u ε : ℝ) (h : IsLUB S u) (he : 0 < ε) :
    (S ∩ Ioc (u-ε) u).Nonempty := h.exists_between (sub_lt_self _ he)

theorem example_2_3_5_a (S : Set ℝ) (hf : S.Finite) (h : S.Nonempty) :
    IsGreatest S (sSup S) ∧ IsLeast S (sInf S) := by
  induction S,hf using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty h).elim
  | @insert a S _ _ ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S; simp [isGreatest_singleton,isLeast_singleton]
    obtain ⟨hu,hl⟩ := ih hne
    have hmax := hu.insert a
    have hmin := hl.insert a
    rw [hmax.isLUB.csSup_eq h,hmin.isGLB.csInf_eq h]
    exact ⟨hmax,hmin⟩

theorem example_2_3_5_b : IsGreatest (Icc (0 : ℝ) 1) 1 ∧ IsLeast (Icc (0 : ℝ) 1) 0 ∧
    ∀ v : ℝ, v < 1 → ∃ x ∈ Icc (0 : ℝ) 1, v < x :=
  ⟨isGreatest_Icc zero_le_one,isLeast_Icc zero_le_one,fun _ h => ⟨1,right_mem_Icc.mpr zero_le_one,h⟩⟩

theorem example_2_3_5_c : IsLUB (Ioo (0 : ℝ) 1) 1 ∧ IsGLB (Ioo (0 : ℝ) 1) 0 ∧
    1 ∉ Ioo (0 : ℝ) 1 ∧ 0 ∉ Ioo (0 : ℝ) 1 :=
  ⟨isLUB_Ioo zero_lt_one,isGLB_Ioo zero_lt_one,by simp⟩

theorem property_2_3_6 (S : Set ℝ) (h : S.Nonempty) (hb : BddAbove S) : ∃ u, IsLUB S u :=
  ⟨sSup S,isLUB_csSup h hb⟩

theorem p049_l54 (S : Set ℝ) (h : S.Nonempty) (hb : BddBelow S) :
    ∃ u, IsLUB ((fun x => -x) '' S) u ∧ IsGLB S (-u) := by
  obtain ⟨w,hw⟩ := hb
  have bd : BddAbove ((fun x => -x) '' S) := by
    refine ⟨-w,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact neg_le_neg (hw hx)
  obtain ⟨u,hu⟩ := property_2_3_6 _ (h.image _) bd
  refine ⟨u,hu,fun x hx => ?_,fun t ht => ?_⟩
  · have hx' : -x ≤ u := hu.1 ⟨x,hx,rfl⟩
    linarith
  · have ht' : u ≤ -t := hu.2 (by rintro _ ⟨x,hx,rfl⟩; exact neg_le_neg (ht hx))
    linarith

abbrev RationalGap := @p047_l03
abbrev UpperBoundSet := @definition_2_3_1_a
abbrev BoundedAbove := @definition_2_3_1_a_bounded
abbrev LowerBoundSet := @definition_2_3_1_b
abbrev BoundedBelow := @definition_2_3_1_b_bounded
abbrev TwoSidedBound := @definition_2_3_1_c
abbrev UnboundedRealSet := @definition_2_3_1_c_unbounded
abbrev LeftRayBounds := @p047_l33
abbrev InfiniteBoundFamilies := @p047_l37
abbrev BoundRays := @figure_2_3_1
abbrev LeastUpperBound := @definition_2_3_2_a
abbrev GreatestLowerBound := @definition_2_3_2_b
abbrev UniqueExtremalBounds := @p048_l09
abbrev SupremumNotation := @p048_l20
abbrev FourBoundPatterns := @p048_l23
abbrev PointwiseUpperBound := @p048_l41
abbrev EquivalentLeastness := @p048_l44
abbrev SupremumByCut := @lemma_2_3_3
abbrev SupremumByTolerance := @lemma_2_3_4
abbrev ApproachingSupremum := @figure_2_3_2
abbrev FiniteExtrema := @example_2_3_5_a
abbrev ClosedUnitBounds := @example_2_3_5_b
abbrev OpenUnitBounds := @example_2_3_5_c
abbrev Completeness := @property_2_3_6
abbrev ReflectedInfimum := @p049_l54

end

end Bartle.RealAnalysis.Chapter02
