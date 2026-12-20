import Trench.IntroductionToRealAnalysis.Chapter01.RealSystem
import Mathlib.Data.EReal.Inv

/-! §1.1. Only real sets are fed to the two endpoint functions. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set
open scoped Pointwise Classical

theorem equation_1_1_12 (x : ℝ) : ⊥ < (x : EReal) ∧ (x : EReal) < ⊤ :=
  ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩

abbrev FiniteBetweenInfinities := equation_1_1_12

def equation_1_1_13 (S : Set ℝ) : EReal := if BddAbove S then ↑(sSup S) else ⊤

abbrev UpperEndpoint := equation_1_1_13

def equation_1_1_14 (S : Set ℝ) : EReal := if BddBelow S then ↑(sInf S) else ⊥

abbrev LowerEndpoint := equation_1_1_14

theorem p016_l36 (S : Set ℝ) (_hn : S.Nonempty) :
    (UpperEndpoint S = ⊤ ↔ ¬BddAbove S) ∧ (LowerEndpoint S = ⊥ ↔ ¬BddBelow S) := by
  unfold UpperEndpoint LowerEndpoint equation_1_1_13 equation_1_1_14
  split_ifs <;> simp_all

abbrev InfiniteEndpointTests := p016_l36

private theorem upper_of_lub {S : Set ℝ} {b : ℝ} (h : IsLUB S b) :
    UpperEndpoint S = ↑b := by
  rw [UpperEndpoint, equation_1_1_13, if_pos h.bddAbove, h.csSup_eq h.nonempty]

private theorem lower_of_glb {S : Set ℝ} {a : ℝ} (h : IsGLB S a) :
    LowerEndpoint S = ↑a := by
  rw [LowerEndpoint, equation_1_1_14, if_pos h.bddBelow, h.csInf_eq h.nonempty]

theorem example_1_1_3 :
    UpperEndpoint (Iio 2) = ↑(2 : ℝ) ∧ LowerEndpoint (Iio 2) = ⊥ ∧
    UpperEndpoint (Ici (-2)) = ⊤ ∧ LowerEndpoint (Ici (-2)) = ↑(-2 : ℝ) ∧
    UpperEndpoint (range ((↑) : ℤ → ℝ)) = ⊤ ∧ LowerEndpoint (range ((↑) : ℤ → ℝ)) = ⊥ := by
  refine ⟨upper_of_lub isLUB_Iio, if_neg ?_, if_neg ?_, lower_of_glb isGLB_Ici,
    if_neg ?_, if_neg ?_⟩
  · rintro ⟨a,h⟩
    exact (sub_lt_self (min a 2) zero_lt_one).not_ge
      (le_trans (min_le_left a 2) (h (show min a 2 - 1 ∈ Iio (2 : ℝ) from
        (sub_lt_self (min a 2) zero_lt_one).trans_le (min_le_right a 2))))
  · rintro ⟨a,h⟩
    have hx : max a (-2) + 1 ∈ Ici (-2 : ℝ) :=
      (le_max_right a (-2)).trans (le_add_of_nonneg_right zero_le_one)
    linarith [h hx, le_max_left a (-2)]
  · rintro ⟨a,h⟩
    obtain ⟨n,hn⟩ := exists_int_gt a
    exact hn.not_ge (h (mem_range_self n))
  · rintro ⟨a,h⟩
    obtain ⟨n,hn⟩ := exists_int_lt a
    exact hn.not_ge (h (mem_range_self n))

abbrev RayAndLatticeEndpoints := example_1_1_3

theorem p017_l15 (x : EReal) : x ≠ ⊥ ∧ x ≠ ⊤ ↔ ∃ y : ℝ, ↑y = x := by
  refine ⟨fun h => ⟨x.toReal,EReal.coe_toReal h.2 h.1⟩, ?_⟩
  rintro ⟨y,rfl⟩
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

abbrev FiniteExtendedCriterion := p017_l15

theorem p017_l21 (x : ℝ) :
    (x : EReal) + ⊤ = ⊤ ∧ (⊤ : EReal) + ↑x = ⊤ ∧ (x : EReal) - ⊤ = ⊥ ∧
    (⊥ : EReal) + ↑x = ⊥ ∧ (x : EReal) / ⊤ = 0 ∧ (x : EReal) / ⊥ = 0 :=
  ⟨EReal.coe_add_top _, EReal.top_add_coe _, EReal.sub_top _, EReal.bot_add _,
    EReal.div_top, EReal.div_bot⟩

abbrev FiniteInfiniteArithmetic := p017_l21

theorem p017_l31 (x : ℝ) (h : 0 < x) :
    (x : EReal)*⊤ = ⊤ ∧ (⊤ : EReal)*↑x = ⊤ ∧
    (x : EReal)*⊥ = ⊥ ∧ (⊥ : EReal)*↑x = ⊥ :=
  ⟨EReal.coe_mul_top_of_pos h, EReal.top_mul_coe_of_pos h,
    EReal.coe_mul_bot_of_pos h, EReal.bot_mul_coe_of_pos h⟩

abbrev InfinitePositiveScaling := p017_l31

theorem p017_l39 (x : ℝ) (h : x < 0) :
    (x : EReal)*⊤ = ⊥ ∧ (⊤ : EReal)*↑x = ⊥ ∧
    (x : EReal)*⊥ = ⊤ ∧ (⊥ : EReal)*↑x = ⊤ :=
  ⟨EReal.coe_mul_top_of_neg h, EReal.top_mul_coe_of_neg h,
    EReal.coe_mul_bot_of_neg h, EReal.bot_mul_coe_of_neg h⟩

abbrev InfiniteNegativeScaling := p017_l39

theorem p017_l47 :
    (⊤ : EReal) + ⊤ = ⊤ ∧ (⊤ : EReal)*⊤ = ⊤ ∧ (⊥ : EReal)*⊥ = ⊤ ∧
    (⊥ : EReal) - ⊤ = ⊥ ∧ (⊤ : EReal)*⊥ = ⊥ ∧ (⊥ : EReal)*⊤ = ⊥ ∧
    max (⊤ : EReal) (-⊤) = ⊤ ∧ max (⊥ : EReal) (-⊥) = ⊤ := by
  simp [EReal.sub_top, EReal.top_add_top]

abbrev InfinitePairsAndMagnitudes := p017_l47

inductive p018_l03 : (EReal → EReal → EReal) → EReal → EReal → Prop
  | difference : p018_l03 (· - ·) ⊤ ⊤
  | product : p018_l03 (· * ·) 0 ⊤
  | quotient : p018_l03 (· / ·) ⊤ ⊤
  | zeros : p018_l03 (· / ·) 0 0

abbrev IndeterminateForm := p018_l03

theorem exercise_1_1_7_a (S : Set ℝ) (hn : S.Nonempty) (hl : BddBelow S) (hu : BddAbove S) :
    sInf S ≤ sSup S ∧ (sInf S = sSup S ↔ ∃ x, S = {x}) := by
  refine ⟨(p016_l31 S hn hl hu).2.2, ?_⟩
  obtain ⟨x,hx⟩ := hn
  constructor
  · intro e
    refine ⟨x, Set.ext fun y => ⟨fun hy => ?_, fun he => ?_⟩⟩
    · change y = x
      linarith [csInf_le hl hx, le_csSup hu hx, csInf_le hl hy, le_csSup hu hy]
    · exact (show y = x from he).symm ▸ hx
  · rintro ⟨y,rfl⟩
    simp

abbrev CoincidentEndpoints := exercise_1_1_7_a

theorem exercise_1_1_7_b (S : Set ℝ) (hn : S.Nonempty) :
    LowerEndpoint S ≤ UpperEndpoint S ∧ (LowerEndpoint S = UpperEndpoint S ↔ ∃ x, S = {x}) := by
  have lower (x : ℝ) (e : S = {x}) : BddBelow S := e.symm ▸ bddBelow_singleton
  have upper (x : ℝ) (e : S = {x}) : BddAbove S := e.symm ▸ bddAbove_singleton
  unfold LowerEndpoint UpperEndpoint equation_1_1_13 equation_1_1_14
  split_ifs with hl hu
  · simpa only [EReal.coe_le_coe_iff,EReal.coe_eq_coe_iff] using exercise_1_1_7_a S hn hl hu
  · have h : ¬∃ x, S = {x} := fun ⟨x,e⟩ => hu (upper x e)
    simp [h]
  · have h : ¬∃ x, S = {x} := fun ⟨x,e⟩ => hl (lower x e)
    simp [h]
  · have h : ¬∃ x, S = {x} := fun ⟨x,e⟩ => hl (lower x e)
    simp [h]

abbrev ExtendedEndpointOrder := exercise_1_1_7_b

abbrev p018_l81 (S T : Set ℝ) :=
  S.Nonempty ∧ T.Nonempty ∧ (∀ x, x ∈ S ∨ x ∈ T) ∧ ∀ s ∈ S, ∀ t ∈ T, s < t

abbrev DedekindPartition := p018_l81

def BoundaryRule (S T : Set ℝ) (b : ℝ) : Prop :=
  (∀ x < b, x ∈ S) ∧ (∀ x > b, x ∈ T)

theorem exercise_1_1_8 (S T : Set ℝ) (h : DedekindPartition S T) :
    ∃! b, BoundaryRule S T b := by
  obtain ⟨hn,⟨t,ht⟩,cover,sep⟩ := h
  have ub : BddAbove S := ⟨t, fun s hs => (sep s hs t ht).le⟩
  have l := property_I S hn ub
  have h₁ : BoundaryRule S T (sSup S) := by
    constructor
    · intro x hx
      exact (cover x).resolve_right fun hxt => hx.not_ge (l.2 fun s hs => (sep s hs x hxt).le)
    · intro x hx
      exact (cover x).resolve_left fun hxs => hx.not_ge (l.1 hxs)
  refine ⟨_, h₁, fun y hy => ?_⟩
  rcases lt_trichotomy y (sSup S) with hlt | he | hgt
  · obtain ⟨z,hz,hz'⟩ := exists_between hlt
    exact (lt_irrefl z (sep _ (h₁.1 z hz') _ (hy.2 z hz))).elim
  · exact he
  · obtain ⟨z,hz,hz'⟩ := exists_between hgt
    exact (lt_irrefl z (sep _ (hy.1 z hz') _ (h₁.2 z hz))).elim

abbrev UniquePartitionBoundary := exercise_1_1_8

theorem exercise_1_1_9
    (cut : ∀ S T, DedekindPartition S T → ∃! b, BoundaryRule S T b)
    (U : Set ℝ) (hn : U.Nonempty) (hu : BddAbove U) : ∃ b, IsLUB U b := by
  obtain ⟨x,hx⟩ := hn
  have h : DedekindPartition (upperBounds U)ᶜ (upperBounds U) := by
    refine ⟨⟨x-1, fun h => (sub_lt_self x zero_lt_one).not_ge (h hx)⟩, hu,
      fun t => (Classical.em (t ∈ upperBounds U)).symm, fun a ha b hb => lt_of_not_ge fun hba => ?_⟩
    exact ha fun _ hy => (hb hy).trans hba
  obtain ⟨b,⟨lo,hi⟩,_⟩ := cut _ _ h
  refine ⟨b, fun y hy => le_of_not_gt fun hby => ?_, fun a ha => le_of_not_gt fun hab => ?_⟩
  · obtain ⟨z,hz,hzy⟩ := exists_between hby
    exact hzy.not_ge (hi z hz hy)
  · obtain ⟨z,hz,hzb⟩ := exists_between hab
    exact lo z hzb fun _ hy => (ha hy).trans hz.le

abbrev CompletenessFromPartition := exercise_1_1_9

abbrev p019_l09 (S T : Set ℝ) := S + T

abbrev MinkowskiSum := p019_l09

theorem exercise_1_1_10_a (S T : Set ℝ) (hs : S.Nonempty) (ht : T.Nonempty) :
    (BddAbove S → BddAbove T → IsLUB (S+T) (sSup S + sSup T)) ∧
    (BddBelow S → BddBelow T → IsGLB (S+T) (sInf S + sInf T)) :=
  ⟨fun u v => (isLUB_csSup hs u).add (isLUB_csSup ht v),
    fun l m => (isGLB_csInf hs l).add (isGLB_csInf ht m)⟩

abbrev SumBounds := exercise_1_1_10_a

private theorem sum_upper {S T : Set ℝ} (hs : S.Nonempty) (ht : T.Nonempty) :
    BddAbove (S+T) ↔ BddAbove S ∧ BddAbove T := by
  refine ⟨?_, fun h => h.1.add h.2⟩
  rintro ⟨b,h⟩
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  exact ⟨⟨b-t,fun _ hx => le_sub_iff_add_le.mpr (h (Set.add_mem_add hx ht))⟩,
    ⟨b-s,fun _ hy => le_sub_iff_add_le.mpr (by rw [add_comm]; exact h (Set.add_mem_add hs hy))⟩⟩

private theorem sum_lower {S T : Set ℝ} (hs : S.Nonempty) (ht : T.Nonempty) :
    BddBelow (S+T) ↔ BddBelow S ∧ BddBelow T := by
  refine ⟨?_, fun h => h.1.add h.2⟩
  rintro ⟨b,h⟩
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  exact ⟨⟨b-t,fun _ hx => sub_le_iff_le_add.mpr (h (Set.add_mem_add hx ht))⟩,
    ⟨b-s,fun _ hy => sub_le_iff_le_add.mpr (by rw [add_comm]; exact h (Set.add_mem_add hs hy))⟩⟩

theorem exercise_1_1_10_b (S T : Set ℝ) (hs : S.Nonempty) (ht : T.Nonempty) :
    UpperEndpoint (S+T) = UpperEndpoint S + UpperEndpoint T ∧
    LowerEndpoint (S+T) = LowerEndpoint S + LowerEndpoint T := by
  obtain ⟨upper,lower⟩ := exercise_1_1_10_a S T hs ht
  constructor
  · by_cases u : BddAbove S
    · by_cases v : BddAbove T
      · rw [upper_of_lub (upper u v), EReal.coe_add,
          upper_of_lub (isLUB_csSup hs u), upper_of_lub (isLUB_csSup ht v)]
      · simp [UpperEndpoint, equation_1_1_13, sum_upper hs ht, u, v, EReal.coe_add_top]
    · by_cases v : BddAbove T <;>
        simp [UpperEndpoint, equation_1_1_13, sum_upper hs ht, u, v,
          EReal.top_add_coe, EReal.top_add_top]
  · by_cases l : BddBelow S
    · by_cases m : BddBelow T
      · rw [lower_of_glb (lower l m), EReal.coe_add,
          lower_of_glb (isGLB_csInf hs l), lower_of_glb (isGLB_csInf ht m)]
      · simp [LowerEndpoint, equation_1_1_14, sum_lower hs ht, m, EReal.add_bot]
    · simp [LowerEndpoint, equation_1_1_14, sum_lower hs ht, l, EReal.bot_add]

abbrev ExtendedSumBounds := exercise_1_1_10_b

abbrev p019_l24 (S T : Set ℝ) := S - T

abbrev MinkowskiDifference := p019_l24

theorem exercise_1_1_11_a (S T : Set ℝ) (hs : S.Nonempty) (ht : T.Nonempty)
    (l : BddBelow S) (u : BddAbove S) (m : BddBelow T) (v : BddAbove T) :
    IsLUB (S-T) (sSup S - sInf T) ∧ IsGLB (S-T) (sInf S - sSup T) :=
  ⟨(isLUB_csSup hs u).sub (isGLB_csInf ht m), (isGLB_csInf hs l).sub (isLUB_csSup ht v)⟩

abbrev DifferenceBounds := exercise_1_1_11_a

theorem exercise_1_1_11_b (S T : Set ℝ) (hs : S.Nonempty) (ht : T.Nonempty) :
    UpperEndpoint (S-T) = UpperEndpoint S - LowerEndpoint T ∧
    LowerEndpoint (S-T) = LowerEndpoint S - UpperEndpoint T := by
  have hu : UpperEndpoint (-T) = -LowerEndpoint T := by
    by_cases h : BddBelow T
    · rw [upper_of_lub (isGLB_csInf ht h).neg, lower_of_glb (isGLB_csInf ht h), EReal.coe_neg]
    · simp [UpperEndpoint, LowerEndpoint, equation_1_1_13, equation_1_1_14, h]
  have hl : LowerEndpoint (-T) = -UpperEndpoint T := by
    by_cases h : BddAbove T
    · rw [lower_of_glb (isLUB_csSup ht h).neg, upper_of_lub (isLUB_csSup ht h), EReal.coe_neg]
    · simp [UpperEndpoint, LowerEndpoint, equation_1_1_13, equation_1_1_14, h]
  have h := exercise_1_1_10_b S (-T) hs ht.neg
  rw [hu, hl, ← sub_eq_add_neg S T] at h
  exact h

abbrev ExtendedDifferenceBounds := exercise_1_1_11_b

private theorem increasing_affine (S : Set ℝ) (a b l u : ℝ) (ha : 0 ≤ a)
    (hl : IsGLB S l) (hu : IsLUB S u) :
    IsGLB ((fun x => a*x+b) '' S) (a*l+b) ∧ IsLUB ((fun x => a*x+b) '' S) (a*u+b) := by
  have h : (fun x => a*x+b) '' S = ((fun x => a*x) '' S) + {b} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact Set.add_mem_add (mem_image_of_mem _ hy) (mem_singleton b)
    · rintro ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩
      exact ⟨y,hy,by rw [show z = b from hz]⟩
  rw [h]
  exact ⟨(hl.mul_left ha).add isGLB_singleton, (hu.mul_left ha).add isLUB_singleton⟩

theorem exercise_1_1_12 (S : Set ℝ) (hn : S.Nonempty) (hl : BddBelow S) (hu : BddAbove S)
    (a b : ℝ) :
    let T := (fun x => a*x+b) '' S
    IsGLB T (if 0 ≤ a then a*sInf S+b else a*sSup S+b) ∧
    IsLUB T (if 0 ≤ a then a*sSup S+b else a*sInf S+b) := by
  intro T
  have l := isGLB_csInf hn hl
  have u := isLUB_csSup hn hu
  split_ifs with h
  · exact increasing_affine S a b _ _ h l u
  · have e : (fun x => -a*x+b) '' (-S) = T := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨-y,hy,by ring⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨-y,by simpa using hy,by ring⟩
    simpa only [e, neg_mul_neg] using
      increasing_affine (-S) (-a) b _ _ (by linarith) u.neg l.neg

abbrev AffineBounds := exercise_1_1_12

end

end Trench.IntroductionToRealAnalysis.Chapter01
