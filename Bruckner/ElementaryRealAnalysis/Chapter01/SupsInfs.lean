import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.NAry
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.DenselyOrdered

/-! # §1.6 — Suprema and infima

Real endpoints are expressed by `IsLUB` and `IsGLB`. For formulas that also
apply to empty or unbounded sets we take bounds after embedding into `EReal`.
-/

noncomputable section

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open Set

abbrev definition_1_9 (E : Set ℝ) (m : ℝ) : Prop := IsLUB E m
abbrev RealSetSupremum := definition_1_9

abbrev definition_1_10 (E : Set ℝ) (m : ℝ) : Prop := IsGLB E m
abbrev RealSetInfimum := definition_1_10

namespace SupsInfs

abbrev extSup (E : Set ℝ) : EReal := sSup (Real.toEReal '' E)
abbrev extInf (E : Set ℝ) : EReal := sInf (Real.toEReal '' E)

variable {E : Set ℝ} {x : ℝ} {z : EReal}

theorem member_le (hx : x ∈ E) : (x : EReal) ≤ extSup E := by
  exact le_sSup ⟨x, hx, rfl⟩

theorem le_member (hx : x ∈ E) : extInf E ≤ (x : EReal) := by
  exact sInf_le ⟨x, hx, rfl⟩

theorem extSup_le : extSup E ≤ z ↔ ∀ x ∈ E, (x : EReal) ≤ z := by
  rw [extSup, sSup_le_iff, forall_mem_image]

theorem le_extInf : z ≤ extInf E ↔ ∀ x ∈ E, z ≤ (x : EReal) := by
  rw [extInf, le_sInf_iff, forall_mem_image]

theorem sup_le_real : extSup E ≤ (x : EReal) ↔ x ∈ upperBounds E := by
  simp only [extSup_le, EReal.coe_le_coe_iff, mem_upperBounds]

theorem real_le_inf : (x : EReal) ≤ extInf E ↔ x ∈ lowerBounds E := by
  simp only [le_extInf, EReal.coe_le_coe_iff, mem_lowerBounds]

end SupsInfs

open SupsInfs

theorem p035_l12 (E : Set ℝ) (m : ℝ) :
    (extSup E = (m : EReal) ↔ definition_1_9 E m) ∧
    (extInf E = (m : EReal) ↔ definition_1_10 E m) := by
  constructor
  · constructor
    · intro h
      refine ⟨sup_le_real.mp h.le, fun y hy => EReal.coe_le_coe_iff.mp ?_⟩
      exact h.ge.trans (sup_le_real.mpr hy)
    · intro h
      refine le_antisymm (sup_le_real.mpr h.1) (EReal.le_of_forall_lt_iff_le.mp ?_)
      exact fun _ hy => EReal.coe_le_coe_iff.mpr (h.2 (sup_le_real.mp hy.le))
  · constructor
    · intro h
      refine ⟨real_le_inf.mp h.ge, fun y hy => EReal.coe_le_coe_iff.mp ?_⟩
      exact (real_le_inf.mpr hy).trans h.le
    · intro h
      refine le_antisymm (EReal.ge_of_forall_gt_iff_ge.mp ?_) (real_le_inf.mpr h.1)
      exact fun _ hy => EReal.coe_le_coe_iff.mpr (h.2 (real_le_inf.mp hy.le))

abbrev FiniteExtendedBounds := p035_l12

theorem p035_l14 : extInf ∅ = ⊤ ∧ extSup ∅ = ⊥ := by
  simp [extInf, extSup]

abbrev EmptyRealSetBounds := p035_l14

theorem p035_l15 (E : Set ℝ) (h : ¬ BddAbove E) : extSup E = ⊤ := by
  refine le_antisymm le_top (EReal.ge_of_forall_gt_iff_ge.mp ?_)
  intro z _
  obtain ⟨x, hx, hz⟩ := not_bddAbove_iff.mp h z
  exact (EReal.coe_le_coe_iff.mpr hz.le).trans (member_le hx)

abbrev UnboundedAboveSupremum := p035_l15

theorem p035_l16 (E : Set ℝ) (h : ¬ BddBelow E) : extInf E = ⊥ := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp ?_) bot_le
  intro z _
  obtain ⟨x, hx, hz⟩ := not_bddBelow_iff.mp h z
  exact (le_member hx).trans (EReal.coe_le_coe_iff.mpr hz.le)

abbrev UnboundedBelowInfimum := p035_l16

theorem p035_l23 (E : Set ℝ) (hE : E.Nonempty) (hb : BddAbove E) :
    ∃ m : ℝ, IsLUB E m := by
  exact Real.exists_isLUB hE hb

abbrev RealCompletenessAxiom := p035_l23

theorem exercise_1_6_1 (E : Set ℝ) :
    BddBelow E ∧ BddAbove E ↔ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ E, |x| < r := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨|a| + |b| + 1, by positivity, fun x hx => abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith [ha hx, neg_le_abs a, abs_nonneg b]
    · linarith [hb hx, le_abs_self b, abs_nonneg a]
  · rintro ⟨r, _, hr⟩
    exact ⟨⟨-r, fun _ hx => (abs_lt.mp (hr _ hx)).1.le⟩,
      ⟨r, fun _ hx => (abs_lt.mp (hr _ hx)).2.le⟩⟩

abbrev BoundedIffStrictAbsoluteBound := exercise_1_6_1

namespace SupsInfs

theorem open_interval (a b : ℝ) (h : a < b) :
    IsLUB (Ioo a b) b ∧ IsGLB (Ioo a b) a ∧
      (¬ ∃ m, IsGreatest (Ioo a b) m) ∧ (¬ ∃ m, IsLeast (Ioo a b) m) := by
  refine ⟨isLUB_Ioo h, isGLB_Ioo h, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact hm.1.2.not_ge ((isLUB_Ioo h).2 hm.2)
  · rintro ⟨m, hm⟩
    exact hm.1.1.not_ge ((isGLB_Ioo h).2 hm.2)

abbrev CountingNumbers : Set ℝ := range (fun n : ℕ => (n : ℝ) + 1)

theorem counting_min : IsLeast CountingNumbers 1 := by
  refine ⟨⟨0, by norm_num⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem both_unbounded (E : Set ℝ) (hu : ∀ x, ∃ y ∈ E, x < y)
    (hl : ∀ x, ∃ y ∈ E, y < x) :
    extSup E = ⊤ ∧ extInf E = ⊥ ∧ (¬ ∃ m, IsGreatest E m) ∧ (¬ ∃ m, IsLeast E m) := by
  have ha := not_bddAbove_iff.mpr hu
  have hb := not_bddBelow_iff.mpr hl
  exact ⟨p035_l15 E ha, p035_l16 E hb, fun ⟨_, h⟩ => ha h.bddAbove,
    fun ⟨_, h⟩ => hb h.bddBelow⟩

end SupsInfs

theorem exercise_1_6_2_a :
    extSup CountingNumbers = ⊤ ∧ IsGLB CountingNumbers 1 ∧
      (¬ ∃ m, IsGreatest CountingNumbers m) ∧ IsLeast CountingNumbers 1 := by
  have hu : ¬ BddAbove CountingNumbers := by
    refine not_bddAbove_iff.mpr fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨(n : ℝ) + 1, ⟨n, rfl⟩, by linarith⟩
  exact ⟨p035_l15 _ hu, counting_min.isGLB, fun ⟨_, hm⟩ => hu hm.bddAbove, counting_min⟩

abbrev PositiveNaturalBounds := exercise_1_6_2_a

theorem exercise_1_6_2_b :
    let E := range (fun n : ℤ => (n : ℝ))
    extSup E = ⊤ ∧ extInf E = ⊥ ∧ (¬ ∃ m, IsGreatest E m) ∧ (¬ ∃ m, IsLeast E m) := by
  refine both_unbounded _ (fun x => ?_) (fun x => ?_)
  · obtain ⟨n, hn⟩ := exists_int_gt x
    exact ⟨n, ⟨n, rfl⟩, hn⟩
  · obtain ⟨n, hn⟩ := exists_int_lt x
    exact ⟨n, ⟨n, rfl⟩, hn⟩

abbrev IntegralBoundsInReals := exercise_1_6_2_b

theorem exercise_1_6_2_c :
    let E := range (fun q : ℚ => (q : ℝ))
    extSup E = ⊤ ∧ extInf E = ⊥ ∧ (¬ ∃ m, IsGreatest E m) ∧ (¬ ∃ m, IsLeast E m) := by
  refine both_unbounded _ (fun x => ?_) (fun x => ?_)
  · obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨q, ⟨q, rfl⟩, hq⟩
  · obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨q, ⟨q, rfl⟩, hq⟩

abbrev RationalBoundsInReals := exercise_1_6_2_c

theorem exercise_1_6_2_d :
    extSup univ = ⊤ ∧ extInf univ = ⊥ ∧
      (¬ ∃ m : ℝ, IsGreatest univ m) ∧ (¬ ∃ m : ℝ, IsLeast univ m) := by
  exact both_unbounded _ (fun x => ⟨x + 1, mem_univ _, by linarith⟩)
    (fun x => ⟨x - 1, mem_univ _, by linarith⟩)

abbrev AllRealBounds := exercise_1_6_2_d

theorem exercise_1_6_2_e :
    let E : Set ℝ := {-3, 2, 5, 7}
    IsLUB E 7 ∧ IsGLB E (-3) ∧ IsGreatest E 7 ∧ IsLeast E (-3) := by
  let E : Set ℝ := {-3, 2, 5, 7}
  have hu : IsGreatest E 7 := by
    refine ⟨by simp [E], ?_⟩
    intro x hx
    simp only [E, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hl : IsLeast E (-3) := by
    refine ⟨by simp [E], ?_⟩
    intro x hx
    simp only [E, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨hu.isLUB, hl.isGLB, hu, hl⟩

abbrev FourPointRealBounds := exercise_1_6_2_e

theorem exercise_1_6_2_f :
    let E := {x : ℝ | x ^ 2 < 2}
    IsLUB E (Real.sqrt 2) ∧ IsGLB E (-Real.sqrt 2) ∧
      (¬ ∃ m, IsGreatest E m) ∧ (¬ ∃ m, IsLeast E m) := by
  have he : {x : ℝ | x ^ 2 < 2} = Ioo (-Real.sqrt 2) (Real.sqrt 2) := by
    ext x
    exact ⟨fun h => ⟨Real.neg_sqrt_lt_of_sq_lt h, Real.lt_sqrt_of_sq_lt h⟩,
      fun h => (sq_lt_sq' h.1 h.2).trans_eq (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))⟩
  dsimp only
  rw [he]
  exact open_interval _ _ (by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)])

abbrev SquareLessThanTwoBounds := exercise_1_6_2_f

theorem exercise_1_6_2_g :
    let E := {x : ℝ | x ^ 2 - x - 1 < 0}
    IsLUB E ((1 + Real.sqrt 5) / 2) ∧ IsGLB E ((1 - Real.sqrt 5) / 2) ∧
      (¬ ∃ m, IsGreatest E m) ∧ (¬ ∃ m, IsLeast E m) := by
  have he : {x : ℝ | x ^ 2 - x - 1 < 0} =
      Ioo ((1 - Real.sqrt 5) / 2) ((1 + Real.sqrt 5) / 2) := by
    ext x
    simp only [mem_setOf_eq, mem_Ioo]
    constructor
    · intro h
      have hs : (2 * x - 1) ^ 2 < 5 := by nlinarith
      constructor <;> linarith [Real.neg_sqrt_lt_of_sq_lt hs, Real.lt_sqrt_of_sq_lt hs]
    · rintro ⟨hl, hu⟩
      have hs := sq_lt_sq' (show -Real.sqrt 5 < 2 * x - 1 by linarith)
        (show 2 * x - 1 < Real.sqrt 5 by linarith)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  dsimp only
  rw [he]
  exact open_interval _ _ (by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)])

abbrev GoldenQuadraticBounds := exercise_1_6_2_g

theorem exercise_1_6_2_h :
    let E := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
    IsLUB E 1 ∧ IsGLB E 0 ∧ IsGreatest E 1 ∧ (¬ ∃ m, IsLeast E m) := by
  let E := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
  have hu : IsGreatest E 1 := by
    refine ⟨⟨0, by norm_num⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have hp : ∀ x ∈ E, 0 < x := by
    rintro _ ⟨n, rfl⟩
    positivity
  have hl : IsGLB E 0 := by
    refine ⟨fun _ hx => (hp _ hx).le, fun y hy => le_of_not_gt fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
    exact hn.not_ge (hy ⟨n, rfl⟩)
  exact ⟨hu.isLUB, hl, hu, fun ⟨_, h⟩ => (hp _ h.1).not_ge (hl.2 h.2)⟩

abbrev ReciprocalNaturalBounds := exercise_1_6_2_h

namespace SupsInfs

abbrev selfRoot (n : ℕ) : ℝ := (n : ℝ) ^ ((n : ℝ)⁻¹)

theorem cube_le_three_pow (n : ℕ) : (n : ℝ) ^ 3 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n < 3
    · interval_cases n <;> norm_num
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
    rw [Nat.cast_succ, pow_succ (3 : ℝ) n]
    calc
      ((n : ℝ) + 1) ^ 3 ≤ (4 / 3 * (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (4 / 3 : ℝ) ^ 3 * (n : ℝ) ^ 3 := mul_pow _ _ _
      _ ≤ 3 * (3 : ℝ) ^ n :=
        mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
      _ = _ := mul_comm _ _

theorem selfRoot_pow {n : ℕ} (hn : n ≠ 0) : selfRoot n ^ n = (n : ℝ) := by
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hn

theorem selfRoot_le_three {n : ℕ} (hn : n ≠ 0) : selfRoot n ≤ selfRoot 3 := by
  have h₃ : 0 ≤ selfRoot 3 := Real.rpow_nonneg (Nat.cast_nonneg 3) _
  apply le_of_pow_le_pow_left₀ (show n * 3 ≠ 0 from mul_ne_zero hn (by decide)) h₃
  rw [pow_mul, selfRoot_pow hn, mul_comm n 3, pow_mul, selfRoot_pow (by decide : 3 ≠ 0)]
  simpa using cube_le_three_pow n

end SupsInfs

theorem exercise_1_6_2_i :
    let E := range (fun n : ℕ => selfRoot (n + 1))
    IsLUB E (selfRoot 3) ∧ IsGLB E 1 ∧ IsGreatest E (selfRoot 3) ∧ IsLeast E 1 := by
  let E := range (fun n : ℕ => selfRoot (n + 1))
  have hu : IsGreatest E (selfRoot 3) := by
    refine ⟨⟨2, rfl⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact selfRoot_le_three (Nat.succ_ne_zero n)
  have hl : IsLeast E 1 := by
    refine ⟨⟨0, by simp [selfRoot]⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply Real.one_le_rpow
    · rw [Nat.cast_succ]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    · positivity
  exact ⟨hu.isLUB, hl.isGLB, hu, hl⟩

abbrev NaturalSelfRootBounds := exercise_1_6_2_i

theorem exercise_1_6_3 (E : Set ℝ) (m : ℝ) :
    IsGreatest E m ↔ IsLUB E m ∧ m ∈ E := by
  exact ⟨fun h => ⟨h.isLUB, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩

abbrev MaximumIffAttainedSupremum := exercise_1_6_3

theorem exercise_1_6_4 (E : Set ℝ) (hne : E.Nonempty) (hf : E.Finite) :
    IsGreatest E (sSup E) := by
  exact (exercise_1_6_3 E _).mpr ⟨isLUB_csSup hne hf.bddAbove, hne.csSup_mem hf⟩

abbrev FiniteRealSupremumIsMaximum := exercise_1_6_4

theorem note_4 (n : ℕ) (E : Set ℝ) (h : E.ncard = n + 1) :
    IsGreatest E (sSup E) := by
  have hp : 0 < E.ncard := by rw [h]; exact Nat.succ_pos n
  have hf := finite_of_ncard_pos hp
  exact exercise_1_6_4 E ((ncard_pos hf).mp hp) hf

abbrev PositiveCardinalitySupremum := note_4

theorem exercise_1_6_5 (x : ℝ) :
    IsGreatest {n : ℤ | (n : ℝ) ≤ x} ⌊x⌋ ∧
      ∀ n : ℤ, ⌊x⌋ = n ↔ x ∈ Ico (n : ℝ) (n + 1) := by
  exact ⟨⟨Int.floor_le x, fun _ hn => Int.le_floor.mpr hn⟩, fun _ => Int.floor_eq_iff⟩

abbrev GreatestIntegerAndGraph := exercise_1_6_5

theorem exercise_1_6_6 (A : Set ℝ) (m : ℝ) :
    let B := (fun x : ℝ => -x) '' A
    (IsGreatest A m ↔ IsLeast B (-m)) ∧ (IsLeast A m ↔ IsGreatest B (-m)) := by
  constructor
  · constructor
    · intro h
      refine ⟨⟨m, h.1, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (h.2 hx)
    · rintro ⟨⟨x, hx, he⟩, hb⟩
      have hxm : x = m := neg_injective he
      exact ⟨hxm ▸ hx, fun y hy => neg_le_neg_iff.mp (hb ⟨y, hy, rfl⟩)⟩
  · constructor
    · intro h
      refine ⟨⟨m, h.1, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (h.2 hx)
    · rintro ⟨⟨x, hx, he⟩, hb⟩
      have hxm : x = m := neg_injective he
      exact ⟨hxm ▸ hx, fun y hy => neg_le_neg_iff.mp (hb ⟨y, hy, rfl⟩)⟩

abbrev NegationExchangesExtrema := exercise_1_6_6

theorem exercise_1_6_7 (A : Set ℝ) :
    let B := (fun x : ℝ => -x) '' A
    extInf B = -extSup A ∧ extSup B = -extInf A := by
  let B := (fun x : ℝ => -x) '' A
  constructor
  · refine le_antisymm (EReal.le_neg.mpr (extSup_le.mpr ?_)) (le_extInf.mpr ?_)
    · intro x hx
      exact EReal.le_neg.mp (le_member (show -x ∈ B from ⟨x, hx, rfl⟩))
    · rintro _ ⟨x, hx, rfl⟩
      exact EReal.neg_le_neg_iff.mpr (member_le hx)
  · refine le_antisymm (extSup_le.mpr ?_) (EReal.neg_le.mpr (le_extInf.mpr ?_))
    · rintro _ ⟨x, hx, rfl⟩
      exact EReal.neg_le_neg_iff.mpr (le_member hx)
    · intro x hx
      exact EReal.neg_le.mp (member_le (show -x ∈ B from ⟨x, hx, rfl⟩))

abbrev NegationExchangesBounds := exercise_1_6_7

theorem exercise_1_6_13 (A B : Set ℝ) :
    extSup (image2 (· + ·) A B) = extSup A + extSup B := by
  refine le_antisymm (extSup_le.mpr ?_) (EReal.add_le_of_forall_lt ?_)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [EReal.coe_add]
    exact add_le_add (member_le ha) (member_le hb)
  · intro x hx y hy
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := lt_sSup_iff.mp hx
    obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := lt_sSup_iff.mp hy
    refine (add_le_add hxa.le hyb.le).trans ?_
    rw [← EReal.coe_add]
    exact member_le ⟨a, ha, b, hb, rfl⟩

abbrev SupremumOfPairwiseSums := exercise_1_6_13

theorem exercise_1_6_8 (A : Set ℝ) (r : ℝ) :
    extSup ((fun x => x + r) '' A) = extSup A + (r : EReal) := by
  simpa only [image2_singleton_right, extSup, image_singleton, sSup_singleton]
    using exercise_1_6_13 A {r}

abbrev SupremumUnderTranslation := exercise_1_6_8

theorem exercise_1_6_9 (A : Set ℝ) (r : ℝ) (hr : 0 < r) :
    extSup ((fun x => x * r) '' A) = extSup A * (r : EReal) := by
  have hd := EReal.le_div_iff_mul_le (a := extSup A)
    (c := extSup ((fun x => x * r) '' A)) (EReal.coe_pos.mpr hr) (EReal.coe_ne_top r)
  refine le_antisymm (extSup_le.mpr ?_) (hd.mp (extSup_le.mpr ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (member_le hx) (EReal.coe_nonneg.mpr hr.le)
  · intro x hx
    apply (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hr) (EReal.coe_ne_top r)).mpr
    rw [← EReal.coe_mul]
    exact member_le ⟨x, hx, rfl⟩

abbrev SupremumUnderPositiveScaling := exercise_1_6_9

theorem exercise_1_6_9_negative (A : Set ℝ) (r : ℝ) (hr : r < 0) :
    extSup ((fun x => x * r) '' A) = extInf A * (r : EReal) := by
  have h := exercise_1_6_9 ((fun x : ℝ => -x) '' A) (-r) (neg_pos.mpr hr)
  rw [(exercise_1_6_7 A).2] at h
  simpa only [image_image, EReal.coe_neg, neg_mul_neg] using h

abbrev SupremumUnderNegativeScaling := exercise_1_6_9_negative

theorem exercise_1_6_10 (A B : Set ℝ) (h : A ⊆ B) :
    extInf B ≤ extInf A ∧ extSup A ≤ extSup B ∧ (A.Nonempty → extInf A ≤ extSup A) := by
  refine ⟨le_extInf.mpr (fun _ ha => le_member (h ha)),
    extSup_le.mpr (fun _ ha => member_le (h ha)), ?_⟩
  rintro ⟨a, ha⟩
  exact (le_member ha).trans (member_le ha)

abbrev BoundsUnderInclusion := exercise_1_6_10

theorem exercise_1_6_11 (A B : Set ℝ) :
    extSup (A ∪ B) = max (extSup A) (extSup B) := by
  rw [extSup, image_union]
  exact sSup_union

abbrev SupremumOfUnion := exercise_1_6_11

theorem exercise_1_6_12 (A B : Set ℝ) :
    extSup (A ∩ B) ≤ min (extSup A) (extSup B) := by
  exact le_min (exercise_1_6_10 _ _ inter_subset_left).2.1
    (exercise_1_6_10 _ _ inter_subset_right).2.1

abbrev SupremumOfIntersectionBound := exercise_1_6_12

theorem exercise_1_6_14 (A B : Set ℝ) :
    let C := image2 (· + ·) A B
    ((A = ∅ ∨ B = ∅) → extInf C = ⊤) ∧
    (A.Nonempty → B.Nonempty → extInf C = extInf A + extInf B) := by
  constructor
  · rintro (rfl | rfl) <;> simp [extInf]
  · rintro ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
    have hA := (le_member ha₀).trans_lt (EReal.coe_lt_top _)
    have hB := (le_member hb₀).trans_lt (EReal.coe_lt_top _)
    refine le_antisymm (EReal.le_add_of_forall_gt (.inr hB.ne) (.inl hA.ne) ?_)
      (le_extInf.mpr ?_)
    · intro x hx y hy
      obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := sInf_lt_iff.mp hx
      obtain ⟨_, ⟨b, hb, rfl⟩, hby⟩ := sInf_lt_iff.mp hy
      refine le_trans ?_ (add_le_add hax.le hby.le)
      rw [← EReal.coe_add]
      exact le_member ⟨a, ha, b, hb, rfl⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [EReal.coe_add]
      exact add_le_add (le_member ha) (le_member hb)

abbrev InfimumOfPairwiseSums := exercise_1_6_14

theorem exercise_1_6_15 (A : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    let S := (fun x : ℝ => x ^ 2) '' A
    0 ≤ extInf S ∧
    (extSup S ≤ ((r ^ 2 : ℝ) : EReal) ↔
      ((-r : ℝ) : EReal) ≤ extInf A ∧ extSup A ≤ (r : EReal)) ∧
    (((r ^ 2 : ℝ) : EReal) ≤ extInf S ↔ ∀ x ∈ A, x ≤ -r ∨ r ≤ x) := by
  refine ⟨le_extInf.mpr ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_nonneg.mpr (sq_nonneg x)
  · rw [sup_le_real, real_le_inf, sup_le_real]
    constructor
    · intro h
      have hs : ∀ x ∈ A, x ^ 2 ≤ r ^ 2 := fun x hx => h ⟨x, hx, rfl⟩
      exact ⟨fun x hx => (abs_le_of_sq_le_sq' (hs x hx) hr).1,
        fun x hx => (abs_le_of_sq_le_sq' (hs x hx) hr).2⟩
    · rintro ⟨hl, hu⟩ _ ⟨x, hx, rfl⟩
      exact sq_le_sq' (hl hx) (hu hx)
  · rw [real_le_inf]
    constructor
    · intro h x hx
      by_cases hl : x ≤ -r
      · exact Or.inl hl
      · exact Or.inr (le_of_not_gt fun hu => (sq_lt_sq' (lt_of_not_ge hl) hu).not_ge
          (h ⟨x, hx, rfl⟩))
    · rintro h _ ⟨x, hx, rfl⟩
      apply le_of_not_gt
      intro hs
      obtain ⟨hl, hu⟩ := abs_lt_of_sq_lt_sq' hs hr
      exact (h x hx).elim hl.not_ge hu.not_ge

abbrev BoundsForSquaredSets := exercise_1_6_15

theorem exercise_1_6_16 (E : Set ℝ) (x : ℝ) :
    x ∉ upperBounds E ↔ ∃ e ∈ E, x < e := by
  simp only [mem_upperBounds, not_forall, not_le, exists_prop]

abbrev FailureOfUpperBound := exercise_1_6_16

theorem exercise_1_6_17 (A : Set ℝ) (x : ℝ) :
    IsLUB A x ↔ (∀ a ∈ A, a ≤ x) ∧ ∀ ε > 0, ∃ a ∈ A, x - ε < a := by
  constructor
  · intro h
    refine ⟨mem_upperBounds.mp h.1, fun ε hε => ?_⟩
    obtain ⟨a, ha, hlt, _⟩ := h.exists_between_sub_self hε
    exact ⟨a, ha, hlt⟩
  · rintro ⟨hu, he⟩
    refine ⟨mem_upperBounds.mpr hu, fun y hy => le_of_not_gt fun h => ?_⟩
    obtain ⟨a, ha, hlt⟩ := he (x - y) (sub_pos.mpr h)
    linarith [hy ha]

abbrev EpsilonCriterionForSupremum := exercise_1_6_17

theorem exercise_1_6_18 (A : Set ℝ) (x : ℝ) :
    IsGLB A x ↔ (∀ a ∈ A, x ≤ a) ∧ ∀ ε > 0, ∃ a ∈ A, a < x + ε := by
  constructor
  · intro h
    refine ⟨mem_lowerBounds.mp h.1, fun ε hε => ?_⟩
    obtain ⟨a, ha, _, hlt⟩ := h.exists_between_self_add hε
    exact ⟨a, ha, hlt⟩
  · rintro ⟨hl, he⟩
    refine ⟨mem_lowerBounds.mpr hl, fun y hy => le_of_not_gt fun h => ?_⟩
    obtain ⟨a, ha, hlt⟩ := he (y - x) (sub_pos.mpr h)
    linarith [hy ha]

abbrev EpsilonCriterionForInfimum := exercise_1_6_18

theorem exercise_1_6_19 (E : Set ℝ) (hne : E.Nonempty) (hb : BddBelow E) :
    ∃ m : ℝ, IsGLB E m := by
  obtain ⟨m, hm⟩ := p035_l23 (lowerBounds E) hb hne.bddAbove_lowerBounds
  exact ⟨m, isLUB_lowerBounds.mp hm⟩

abbrev InfimumFromSupremumCompleteness := exercise_1_6_19

abbrev exercise_1_6_20_definition (f : ℝ → ℝ) : Prop :=
  BddBelow (range f) ∧ BddAbove (range f)

abbrev BoundedRealFunction := exercise_1_6_20_definition

theorem exercise_1_6_20 (c : ℝ) :
    BoundedRealFunction (fun _ => c) ∧
      ¬ BoundedRealFunction (fun x => x + c) := by
  constructor
  · constructor
    · exact ⟨c, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩
    · exact ⟨c, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩
  · rintro ⟨_, m, hm⟩
    have h := hm (show (m - c + 1) + c ∈ range (fun x : ℝ => x + c) from ⟨_, rfl⟩)
    linarith

abbrev ConstantAndUnboundedTranslations := exercise_1_6_20

theorem exercise_1_6_20_sup :
    ∃ f : ℝ → ℝ, BoundedRealFunction f ∧ IsLUB (range f) 1 ∧
      ¬ ∃ m, IsGreatest (range f) m := by
  classical
  let f : ℝ → ℝ := fun x => if x ∈ Ioo (0 : ℝ) 1 then x else 1 / 2
  have hf : range f = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simpa only [f, if_pos hy] using hy
      · rw [show f y = 1 / 2 from if_neg hy]
        norm_num [mem_Ioo]
    · intro hx
      exact ⟨x, if_pos hx⟩
  refine ⟨f, ?_⟩
  unfold BoundedRealFunction exercise_1_6_20_definition
  rw [hf]
  have h := open_interval 0 1 zero_lt_one
  exact ⟨⟨h.2.1.bddBelow, h.1.bddAbove⟩, h.1, h.2.2.1⟩

abbrev FunctionWithUnattainedSupremum := exercise_1_6_20_sup

namespace SupsInfs

abbrev separations (A B : Set ℝ) := image2 (fun a b : ℝ => |a - b|) A B

theorem separation_nonneg (A B : Set ℝ) : 0 ∈ lowerBounds (separations A B) := by
  rintro _ ⟨a, _, b, _, rfl⟩
  exact abs_nonneg _

end SupsInfs

/-- The real-valued distance is used only for two nonempty sets. -/
def exercise_1_6_23_definition (A B : Set ℝ) : ℝ := sInf (separations A B)

abbrev RealSetDistance := exercise_1_6_23_definition

theorem exercise_1_6_23 (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty) :
    IsGLB (separations A B) (RealSetDistance A B) := by
  exact isGLB_csInf (ha.image2 hb) ⟨0, separation_nonneg A B⟩

abbrev RealSetDistanceIsInfimum := exercise_1_6_23

theorem exercise_1_6_23_a : RealSetDistance CountingNumbers CountingNumbersᶜ = 0 := by
  have hc : (CountingNumbersᶜ : Set ℝ).Nonempty :=
    ⟨0, fun h => zero_lt_one.not_ge (counting_min.2 h)⟩
  apply (exercise_1_6_23 CountingNumbers CountingNumbersᶜ counting_min.nonempty hc).unique
  refine (exercise_1_6_18 _ _).mpr ⟨mem_lowerBounds.mp (separation_nonneg _ _), ?_⟩
  intro ε hε
  have hb : 1 - ε / 2 ∈ CountingNumbersᶜ := by
    intro h
    linarith [counting_min.2 h]
  refine ⟨|1 - (1 - ε / 2)|, ⟨1, counting_min.1, 1 - ε / 2, hb, rfl⟩, ?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (1 - ε / 2))]
  linarith

abbrev CountingNumbersComplementDistance := exercise_1_6_23_a

theorem exercise_1_6_23_b (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hfa : A.Finite) (hfb : B.Finite) :
    IsLeast (separations A B) (RealSetDistance A B) ∧
      ∃ a ∈ A, ∃ b ∈ B, RealSetDistance A B = |a - b| := by
  have hne : (separations A B).Nonempty := ha.image2 hb
  have hm : RealSetDistance A B ∈ separations A B := hne.csInf_mem (hfa.image2 _ hfb)
  refine ⟨⟨hm, (exercise_1_6_23 A B ha hb).1⟩, ?_⟩
  obtain ⟨a, hA, b, hB, he⟩ := hm
  exact ⟨a, hA, b, hB, he.symm⟩

abbrev FiniteSetDistanceIsMinimum := exercise_1_6_23_b

namespace SupsInfs

theorem singleton_distance (x : ℝ) (B : Set ℝ) (hb : B.Nonempty) :
    RealSetDistance {x} B = Metric.infDist x B := by
  apply (exercise_1_6_23 _ _ (singleton_nonempty x) hb).unique
  rw [separations, image2_singleton_left]
  exact Metric.isGLB_infDist hb

end SupsInfs

theorem exercise_1_6_23_c (x : ℝ) :
    RealSetDistance {x} (Icc 0 1) = 0 ↔ x ∈ Icc 0 1 := by
  have hn := nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [singleton_distance x _ hn]
  exact (isClosed_Icc.mem_iff_infDist_zero hn).symm

abbrev ZeroDistanceToClosedUnitInterval := exercise_1_6_23_c

theorem exercise_1_6_23_d (x : ℝ) :
    RealSetDistance {x} (Ioo 0 1) = 0 ↔ x ∈ Icc 0 1 := by
  have hn := nonempty_Ioo.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  rw [singleton_distance x _ hn, ← Metric.mem_closure_iff_infDist_zero hn,
    closure_Ioo (ne_of_lt (show (0 : ℝ) < 1 from zero_lt_one))]

abbrev ZeroDistanceToOpenUnitInterval := exercise_1_6_23_d

end Bruckner.ElementaryRealAnalysis.Chapter01
