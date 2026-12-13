import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §8.2, Exercises 6–10 and Note 227. We identify the common limit from
particular sums. The only interval-integral evaluation is the separate
calculus check in Exercise 8.2.8. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Filter Set
open scoped Topology

noncomputable section

variable {a b I : ℝ} {f : ℝ → ℝ}

private theorem shrinkingTaggedSums {x t : ℕ → ℕ → ℝ} (hI : HasRiemannIntegral f a b I)
    (hp : ∀ n, 0 < n → OrderedPartition a b n (x n))
    (ht : ∀ n, 0 < n → TagsOn n (x n) (t n))
    (hm : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, MeshBelow n (x n) δ) :
    Tendsto (fun n => TaggedSum f n (x n) (t n)) atTop (𝓝 I) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hI.2 ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hm δ hδ] with n hn hmesh
  rw [Real.dist_eq]
  exact h n (x n) (t n) (hp n hn) hmesh (ht n hn)

abbrev UnitPowerNode (n i : ℕ) : ℝ := (i : ℝ) / n

private theorem unitPowerWidth (n i : ℕ) :
    UnitPowerNode n (i + 1) - UnitPowerNode n i = 1 / (n : ℝ) := by
  simp only [UnitPowerNode, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]

private theorem unitPowerPartition (n : ℕ) (hn : 0 < n) :
    OrderedPartition 0 1 n (UnitPowerNode n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨hn, by simp [UnitPowerNode], div_self hn'.ne', fun i _ => ?_⟩
  rw [← sub_pos, unitPowerWidth]
  exact one_div_pos.mpr hn'

-- On each piece the change in the next power lies between the two
-- endpoint rectangles multiplied by p + 1. No power-sum formula is needed.
private theorem powerChangeBounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (p : ℕ) :
    ((p : ℝ) + 1) * ((v - u) * u ^ p) ≤ v ^ (p + 1) - u ^ (p + 1) ∧
    v ^ (p + 1) - u ^ (p + 1) ≤ ((p : ℝ) + 1) * ((v - u) * v ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_succ]
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv (p + 1))
      (sub_nonneg.mpr huv)
    constructor
    · calc
        _ = u * (((p : ℝ) + 1) * ((v - u) * u ^ p)) + (v - u) * u ^ (p + 1) := by
          simp only [Nat.succ_eq_add_one, pow_succ]
          ring
        _ ≤ u * (v ^ (p + 1) - u ^ (p + 1)) + (v - u) * v ^ (p + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.1 hu) hpow
        _ = _ := by simp only [Nat.succ_eq_add_one, pow_succ]; ring
    · calc
        _ = v * (v ^ (p + 1) - u ^ (p + 1)) + (v - u) * u ^ (p + 1) := by
          simp only [Nat.succ_eq_add_one, pow_succ]
          ring
        _ ≤ v * (((p : ℝ) + 1) * ((v - u) * v ^ p)) + (v - u) * v ^ (p + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 (hu.trans huv)) hpow
        _ = _ := by simp only [Nat.succ_eq_add_one, pow_succ]; ring

private theorem unitPowerBounds {n : ℕ} {x : ℕ → ℝ} (hp : OrderedPartition 0 1 n x)
    (p : ℕ) :
    ((p : ℝ) + 1) * TaggedSum (fun z => z ^ p) n x x ≤ 1 ∧
    1 ≤ ((p : ℝ) + 1) * TaggedSum (fun z => z ^ p) n x (fun i => x (i + 1)) := by
  have he : (∑ i ∈ Finset.range n, (x (i + 1) ^ (p + 1) - x i ^ (p + 1))) = 1 := by
    rw [Finset.sum_range_sub (fun i => x i ^ (p + 1)), hp.2.2.1, hp.2.1,
      one_pow, zero_pow (Nat.succ_ne_zero p), sub_zero]
  have hcell (i : ℕ) (hi : i ∈ Finset.range n) :=
    powerChangeBounds (cellSubset hp (Finset.mem_range.mp hi)
      (leftTags hp i (Finset.mem_range.mp hi))).1 (hp.2.2.2 i (Finset.mem_range.mp hi)).le p
  constructor
  · rw [TaggedSum, p510_l19, Finset.mul_sum]
    refine le_trans ?_ he.le
    exact Finset.sum_le_sum fun i hi => (hcell i hi).1
  · rw [TaggedSum, p510_l19, Finset.mul_sum]
    exact he.ge.trans (Finset.sum_le_sum fun i hi => (hcell i hi).2)

theorem exercise_8_2_6 (p : ℕ) :
    HasCauchyIntegral (fun z => z ^ p) 0 1 (1 / ((p : ℝ) + 1)) ∧
    Tendsto (fun n => TaggedSum (fun z => z ^ p) n (UnitPowerNode n) (UnitPowerNode n))
      atTop (𝓝 (1 / ((p : ℝ) + 1))) ∧
    Tendsto (fun n => TaggedSum (fun z => z ^ p) n (UnitPowerNode n)
      (fun i => UnitPowerNode n (i + 1))) atTop (𝓝 (1 / ((p : ℝ) + 1))) := by
  have hf : ContinuousOn (fun z : ℝ => z ^ p) (Icc 0 1) := continuousOn_id.pow p
  obtain ⟨I, hI⟩ := theorem_8_1 zero_lt_one hf
  have hm (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, MeshBelow n (UnitPowerNode n) δ := by
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hδ)] with n hn
    exact fun i _ => (unitPowerWidth n i).trans_lt hn
  have hl := shrinkingTaggedSums (t := UnitPowerNode) hI unitPowerPartition
    (fun n hn => leftTags (unitPowerPartition n hn)) hm
  have hr := shrinkingTaggedSums (t := fun n i => UnitPowerNode n (i + 1)) hI
    unitPowerPartition (fun n hn => rightTags (unitPowerPartition n hn)) hm
  have he : I = 1 / ((p : ℝ) + 1) := by
    apply (eq_div_iff (by positivity : (p : ℝ) + 1 ≠ 0)).mpr
    rw [mul_comm]
    apply le_antisymm
    · apply le_of_tendsto (hl.const_mul ((p : ℝ) + 1))
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (unitPowerBounds (unitPowerPartition n hn) p).1
    · apply ge_of_tendsto (hr.const_mul ((p : ℝ) + 1))
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (unitPowerBounds (unitPowerPartition n hn) p).2
  rw [← he]
  exact ⟨⟨hf, hI⟩, hl, hr⟩

abbrev NaturalPowersByEqualPartitions := exercise_8_2_6

abbrev GeometricPowerRatio (a b : ℝ) (n : ℕ) : ℝ := (b / a) ^ ((n : ℝ)⁻¹)

abbrev GeometricPowerNode (a b : ℝ) (n i : ℕ) : ℝ := a * GeometricPowerRatio a b n ^ i

private theorem geometricRatioLarge (ha : 0 < a) (hab : a < b) {n : ℕ} (hn : 0 < n) :
    1 < GeometricPowerRatio a b n :=
  Real.one_lt_rpow ((one_lt_div ha).mpr hab) (inv_pos.mpr (Nat.cast_pos.mpr hn))

private theorem geometricRatioLimit (ha : 0 < a) (hab : a < b) :
    Tendsto (GeometricPowerRatio a b) atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (tendsto_const_nhds (x := b / a)).rpow
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) (.inl (div_pos (ha.trans hab) ha).ne')
    rwa [Real.rpow_zero] at h
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (geometricRatioLarge ha hab hn).ne'

private theorem geometricNodeStep (a b : ℝ) (n i : ℕ) :
    GeometricPowerNode a b n (i + 1) =
      GeometricPowerNode a b n i * GeometricPowerRatio a b n := by
  simp only [GeometricPowerNode, pow_succ, mul_assoc]

theorem geometricPowerWidth (a b : ℝ) (n i : ℕ) :
    GeometricPowerNode a b n (i + 1) - GeometricPowerNode a b n i =
      a * (GeometricPowerRatio a b n - 1) * GeometricPowerRatio a b n ^ i := by
  rw [geometricNodeStep]
  unfold GeometricPowerNode
  ring

private theorem geometricPowerPartition (ha : 0 < a) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    OrderedPartition a b n (GeometricPowerNode a b n) := by
  refine ⟨hn, by simp [GeometricPowerNode], ?_, ?_⟩
  · have hq : GeometricPowerRatio a b n ^ n = b / a :=
      Real.rpow_inv_natCast_pow (div_pos (ha.trans hab) ha).le hn.ne'
    exact (congrArg (a * ·) hq).trans (mul_div_cancel₀ b ha.ne')
  · intro i _
    have hq := geometricRatioLarge ha hab hn
    rw [geometricNodeStep]
    exact lt_mul_of_one_lt_right (mul_pos ha (pow_pos (zero_lt_one.trans hq) i)) hq

private theorem geometricPowerMesh (ha : 0 < a) (hab : a < b) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, MeshBelow n (GeometricPowerNode a b n) δ := by
  have hq := (tendsto_nhdsWithin_iff.mp (geometricRatioLimit ha hab)).1
  have hw : Tendsto (fun n => b * (GeometricPowerRatio a b n - 1)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (hq.sub_const 1).const_mul b
  filter_upwards [eventually_gt_atTop (0 : ℕ), hw.eventually (gt_mem_nhds hδ)] with n hn h
  intro i hi
  have hp := geometricPowerPartition ha hab n hn
  have hle := (cellSubset hp hi (leftTags hp i hi)).2
  calc
    _ = GeometricPowerNode a b n i * (GeometricPowerRatio a b n - 1) := by
      rw [geometricPowerWidth]
      unfold GeometricPowerNode
      ring
    _ ≤ b * (GeometricPowerRatio a b n - 1) :=
      mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (geometricRatioLarge ha hab hn).le)
    _ < δ := h

-- A single factor depending on q converts every rectangle into an
-- increment. Only its limit at q = 1 uses a derivative, not an integral.
private theorem geometricEvaluation {F : ℝ → ℝ} {c : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hc : c ≠ 0) (hd : HasDerivAt F c 1)
    (hcell : ∀ u q : ℝ, 0 < u → 1 < q →
      slope F 1 q * ((u * q - u) * f u) = F (u * q) - F u) :
    HasCauchyIntegral f a b ((F b - F a) / c) ∧
    Tendsto (fun n => TaggedSum f n (GeometricPowerNode a b n) (GeometricPowerNode a b n))
      atTop (𝓝 ((F b - F a) / c)) := by
  obtain ⟨I, hI⟩ := theorem_8_1 hab hf
  have hs := shrinkingTaggedSums (t := GeometricPowerNode a b) hI
    (geometricPowerPartition ha hab) (fun n hn => leftTags (geometricPowerPartition ha hab n hn))
    (geometricPowerMesh ha hab)
  have hfactor := hd.tendsto_slope.comp (geometricRatioLimit ha hab)
  have he : c * I = F b - F a := by
    apply tendsto_nhds_unique (hfactor.mul hs)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp := geometricPowerPartition ha hab n hn
    symm
    simp only [Function.comp_apply, TaggedSum, p510_l19, Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range n, (F (GeometricPowerNode a b n (i + 1)) -
          F (GeometricPowerNode a b n i)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hu := ha.trans_le (cellSubset hp hi' (leftTags hp i hi')).1
        rw [geometricNodeStep]
        exact hcell _ _ hu (geometricRatioLarge ha hab hn)
      _ = _ := by
        rw [Finset.sum_range_sub (fun i => F (GeometricPowerNode a b n i)), hp.2.2.1, hp.2.1]
  have hval : I = (F b - F a) / c := (eq_div_iff hc).mpr ((mul_comm I c).trans he)
  rw [← hval]
  exact ⟨⟨hf, hI⟩, hs⟩

theorem exercise_8_2_7 (ha : 0 < a) (hab : a < b) (p : ℝ) :
    HasCauchyIntegral (fun z => z ^ p) a b
      (if p = -1 then Real.log b - Real.log a else (b ^ (p + 1) - a ^ (p + 1)) / (p + 1)) ∧
    Tendsto (fun n => TaggedSum (fun z => z ^ p) n
      (GeometricPowerNode a b n) (GeometricPowerNode a b n)) atTop
      (𝓝 (if p = -1 then Real.log b - Real.log a else (b ^ (p + 1) - a ^ (p + 1)) / (p + 1))) := by
  have hf : ContinuousOn (fun z : ℝ => z ^ p) (Icc a b) :=
    continuousOn_id.rpow_const fun _ hz => .inl (ha.trans_le hz.1).ne'
  by_cases hp : p = -1
  · rw [if_pos hp]
    have hd : HasDerivAt Real.log 1 1 := by
      simpa only [inv_one] using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
    have hcell (u q : ℝ) (hu : 0 < u) (hq : 1 < q) :
        slope Real.log 1 q * ((u * q - u) * u ^ p) = Real.log (u * q) - Real.log u := by
      rw [hp, Real.rpow_neg_one, slope_def_field, Real.log_one,
        Real.log_mul hu.ne' (zero_lt_one.trans hq).ne']
      field_simp [hu.ne', sub_ne_zero.mpr hq.ne'] <;> ring
    simpa only [div_one] using geometricEvaluation ha hab hf one_ne_zero hd hcell
  · rw [if_neg hp]
    have hc : p + 1 ≠ 0 := fun h => hp (eq_neg_of_add_eq_zero_left h)
    have hd : HasDerivAt (fun z : ℝ => z ^ (p + 1)) (p + 1) 1 := by
      simpa only [Real.one_rpow, mul_one] using
        Real.hasDerivAt_rpow_const (x := 1) (p := p + 1) (.inl one_ne_zero)
    refine geometricEvaluation ha hab hf hc hd ?_
    intro u q hu hq
    rw [slope_def_field, Real.one_rpow, Real.mul_rpow hu.le (zero_lt_one.trans hq).le,
      Real.rpow_add_one hu.ne' p]
    field_simp [sub_ne_zero.mpr hq.ne'] <;> ring

abbrev RealPowersByGeometricPartitions := @exercise_8_2_7

theorem exercise_8_2_8 :
    HasCauchyIntegral (fun z => 1 / z ^ 2) 1 2 (1 / 2) ∧
    Tendsto (fun n => TaggedSum (fun z => 1 / z ^ 2) n
      (GeometricPowerNode 1 2 n) (GeometricPowerNode 1 2 n)) atTop (𝓝 (1 / 2 : ℝ)) ∧
    (∫ z in (1 : ℝ)..2, 1 / z ^ 2) = (1 / 2 : ℝ) := by
  have hfun : (fun z : ℝ => z ^ (-2 : ℝ)) = (fun z => 1 / z ^ 2) := by
    funext z
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat, inv_pow, one_div]
  have hval : ((2 : ℝ) ^ ((-2 : ℝ) + 1) - (1 : ℝ) ^ ((-2 : ℝ) + 1)) /
      ((-2 : ℝ) + 1) = 1 / 2 := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  have hs := exercise_8_2_7 zero_lt_one (by norm_num : (1 : ℝ) < 2) (-2)
  rw [hfun, if_neg (by norm_num : (-2 : ℝ) ≠ -1), hval] at hs
  refine ⟨hs.1, hs.2, ?_⟩
  have h₀ : (0 : ℝ) ∉ uIcc 1 2 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num [mem_Icc]
  have hcheck := integral_rpow (a := 1) (b := 2) (r := -2) (Or.inr ⟨by norm_num, h₀⟩)
  rwa [hfun, hval] at hcheck

abbrev GeometricInverseSquareAndCalculusCheck := exercise_8_2_8

-- For the next two tag choices *every* partition gives the same sum.
-- Arbitrarily fine such partitions force this value to be the common
-- limit even when the tags are allowed to vary freely.
private theorem exactTagSums (tag : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (ha : 0 < a) (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hcell : ∀ u v : ℝ, 0 < u → u < v →
      tag u v ∈ Icc u v ∧ (v - u) * f (tag u v) = F v - F u) :
    (∀ (n : ℕ) (x : ℕ → ℝ), OrderedPartition a b n x →
      TagsOn n x (fun i => tag (x i) (x (i + 1))) ∧
      TaggedSum f n x (fun i => tag (x i) (x (i + 1))) = F b - F a) ∧
    HasCauchyIntegral f a b (F b - F a) := by
  have hsum (n : ℕ) (x : ℕ → ℝ) (hp : OrderedPartition a b n x) :
      TagsOn n x (fun i => tag (x i) (x (i + 1))) ∧
      TaggedSum f n x (fun i => tag (x i) (x (i + 1))) = F b - F a := by
    have hpiece (i : ℕ) (hi : i < n) :=
      hcell (x i) (x (i + 1)) (ha.trans_le (cellSubset hp hi (leftTags hp i hi)).1)
        (hp.2.2.2 i hi)
    refine ⟨fun i hi => (hpiece i hi).1, ?_⟩
    rw [TaggedSum, p510_l19]
    calc
      _ = ∑ i ∈ Finset.range n, (F (x (i + 1)) - F (x i)) :=
        Finset.sum_congr rfl fun i hi => (hpiece i (Finset.mem_range.mp hi)).2
      _ = _ := by rw [Finset.sum_range_sub (fun i => F (x i)), hp.2.2.1, hp.2.1]
  refine ⟨hsum, hf, ?_⟩
  obtain ⟨J, hJ⟩ := theorem_8_1 hab hf
  have he : F b - F a = J := by
    by_contra hne
    obtain ⟨δ, hδ, h⟩ := hJ.2 _ (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hab hδ
    obtain ⟨ht, hv⟩ := hsum n x hp
    have hlt := h n x (fun i => tag (x i) (x (i + 1))) hp hm ht
    rw [hv] at hlt
    exact (lt_irrefl _ hlt)
  rwa [he]

abbrev GeometricMeanTag (u v : ℝ) : ℝ := Real.sqrt (v * u)

theorem exercise_8_2_9 (ha : 0 < a) (hab : a < b) :
    (∀ (n : ℕ) (x : ℕ → ℝ), OrderedPartition a b n x →
      TagsOn n x (fun i => GeometricMeanTag (x i) (x (i + 1))) ∧
      TaggedSum (fun z => 1 / z ^ 2) n x (fun i => GeometricMeanTag (x i) (x (i + 1))) =
        1 / a - 1 / b) ∧
    HasCauchyIntegral (fun z => 1 / z ^ 2) a b (1 / a - 1 / b) := by
  have hf : ContinuousOn (fun z : ℝ => 1 / z ^ 2) (Icc a b) :=
    continuousOn_const.div₀ (continuousOn_id.pow 2) fun _ hz =>
      pow_ne_zero _ (ha.trans_le hz.1).ne'
  have hcell (u v : ℝ) (hu : 0 < u) (huv : u < v) :
      GeometricMeanTag u v ∈ Icc u v ∧
      (v - u) * (1 / GeometricMeanTag u v ^ 2) = -(1 / v) - -(1 / u) := by
    have hv := hu.trans huv
    have hprod := (mul_pos hv hu).le
    refine ⟨⟨(Real.le_sqrt hu.le hprod).mpr ?_, Real.sqrt_le_iff.mpr ⟨hv.le, ?_⟩⟩, ?_⟩
    · rw [sq]
      exact mul_le_mul_of_nonneg_right huv.le hu.le
    · rw [sq]
      exact mul_le_mul_of_nonneg_left huv.le hv.le
    · rw [GeometricMeanTag, Real.sq_sqrt hprod]
      field_simp [hu.ne', hv.ne'] <;> ring
  simpa only [neg_sub_neg] using
    exactTagSums GeometricMeanTag (fun z => -(1 / z)) ha hab hf hcell

abbrev ReciprocalSquareAtGeometricMeanTags := @exercise_8_2_9

theorem note_227 (ha : 0 < a) (hab : a < b) (k : ℕ → ℕ) (x : ℕ → ℕ → ℝ)
    (hp : ∀ j, OrderedPartition a b (k j) (x j)) :
    (∀ j, TagsOn (k j) (x j) (fun i => GeometricMeanTag (x j i) (x j (i + 1))) ∧
      TaggedSum (fun z => 1 / z ^ 2) (k j) (x j)
        (fun i => GeometricMeanTag (x j i) (x j (i + 1))) = 1 / a - 1 / b) ∧
    Tendsto (fun j => TaggedSum (fun z => 1 / z ^ 2) (k j) (x j)
      (fun i => GeometricMeanTag (x j i) (x j (i + 1)))) atTop (𝓝 (1 / a - 1 / b)) ∧
    HasRiemannIntegral (fun z => 1 / z ^ 2) a b (1 / a - 1 / b) := by
  obtain ⟨hs, hi⟩ := exercise_8_2_9 ha hab
  exact ⟨fun j => hs _ _ (hp j), tendsto_const_nhds.congr fun j => (hs _ _ (hp j)).2.symm, hi.2⟩

abbrev GeometricMeanSumsAreConstantEvenWithoutMeshDecay := @note_227

abbrev SquaredRootMeanTag (u v : ℝ) : ℝ := ((Real.sqrt v + Real.sqrt u) / 2) ^ 2

theorem exercise_8_2_10 (ha : 0 < a) (hab : a < b) :
    (∀ (n : ℕ) (x : ℕ → ℝ), OrderedPartition a b n x →
      TagsOn n x (fun i => SquaredRootMeanTag (x i) (x (i + 1))) ∧
      TaggedSum (fun z => 1 / Real.sqrt z) n x (fun i => SquaredRootMeanTag (x i) (x (i + 1))) =
        2 * (Real.sqrt b - Real.sqrt a)) ∧
    HasCauchyIntegral (fun z => 1 / Real.sqrt z) a b (2 * (Real.sqrt b - Real.sqrt a)) := by
  have hf : ContinuousOn (fun z : ℝ => 1 / Real.sqrt z) (Icc a b) :=
    continuousOn_const.div₀ Real.continuous_sqrt.continuousOn fun _ hz =>
      (Real.sqrt_pos.mpr (ha.trans_le hz.1)).ne'
  have hcell (u v : ℝ) (hu : 0 < u) (huv : u < v) :
      SquaredRootMeanTag u v ∈ Icc u v ∧
      (v - u) * (1 / Real.sqrt (SquaredRootMeanTag u v)) =
        2 * Real.sqrt v - 2 * Real.sqrt u := by
    have hv := hu.trans huv
    have hs := Real.sqrt_le_sqrt huv.le
    have hm := half_pos (add_pos (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hu))
    have hlo : Real.sqrt u ≤ (Real.sqrt v + Real.sqrt u) / 2 := by linarith only [hs]
    have hhi : (Real.sqrt v + Real.sqrt u) / 2 ≤ Real.sqrt v := by linarith only [hs]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (Real.sq_sqrt hu.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg u) hlo 2)
    · exact (pow_le_pow_left₀ hm.le hhi 2).trans_eq (Real.sq_sqrt hv.le)
    · rw [SquaredRootMeanTag, Real.sqrt_sq hm.le, mul_one_div, div_eq_iff hm.ne']
      nlinarith only [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  simpa only [← mul_sub] using
    exactTagSums SquaredRootMeanTag (fun z => 2 * Real.sqrt z) ha hab hf hcell

abbrev ReciprocalRootAtSquaredRootMeanTags := @exercise_8_2_10

end

end Bruckner.ElementaryRealAnalysis.Chapter08
