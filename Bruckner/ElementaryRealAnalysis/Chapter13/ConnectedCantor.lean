import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometry
import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.CantorSet

/-! §13.6, Exercises 42, 43 and 45. Use the unique ternary addresses
with digits 0 and 2. Index zero is the first digit after the point. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter11
open Chapter06 (CantorMiddleThirdSet)

private def interleave (p : (ℕ → Bool) × (ℕ → Bool)) (k : ℕ) : Bool :=
  if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2)

private theorem interleave_even (p : (ℕ → Bool) × (ℕ → Bool)) (k : ℕ) :
    interleave p (2 * k) = p.1 k := by
  rw [interleave, if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega]

private theorem interleave_odd (p : (ℕ → Bool) × (ℕ → Bool)) (k : ℕ) :
    interleave p (2 * k + 1) = p.2 k := by
  rw [interleave, if_neg (show (2 * k + 1) % 2 ≠ 0 by omega),
    show (2 * k + 1) / 2 = k by omega]

private def weave : (ℕ → Bool) × (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := interleave
  invFun z := (fun k => z (2 * k), fun k => z (2 * k + 1))
  left_inv p := Prod.ext (funext (interleave_even p)) (funext (interleave_odd p))
  right_inv z := by
    funext k
    rw [interleave]
    split
    · exact congrArg z (show 2 * (k / 2) = k by omega)
    · exact congrArg z (show 2 * (k / 2) + 1 = k by omega)
  continuous_toFun := by
    apply continuous_pi
    intro k
    by_cases hk : k % 2 = 0
    · simp only [interleave, if_pos hk]
      exact (continuous_apply _).comp continuous_fst
    · simp only [interleave, if_neg hk]
      exact (continuous_apply _).comp continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun k => continuous_apply (2 * k)
    · exact continuous_pi fun k => continuous_apply (2 * k + 1)

theorem note_327 :
    ∃ h : cantorSet × cantorSet ≃ₜ cantorSet, ∀ a b : cantorSet, ∀ k : ℕ,
      (cantorToTernary (h (a, b))).get (2 * k) = (cantorToTernary a).get k ∧
      (cantorToTernary (h (a, b))).get (2 * k + 1) = (cantorToTernary b).get k := by
  let e := cantorSetHomeomorphNatToBool
  let h := (e.prodCongr e).trans (weave.trans e.symm)
  refine ⟨h, fun a b k => ?_⟩
  have he : e (h (a, b)) = interleave (e a, e b) :=
    e.apply_symm_apply (interleave (e a, e b))
  have digit (x : cantorSet) (i : ℕ) :
      (cantorToTernary x).get i = cond (e x i) (2 : Fin 3) 0 := rfl
  simp only [digit, he, interleave_even, interleave_odd, and_self]

abbrev InterleavingTernaryCantorAddresses := note_327

private def planarCantorProduct :
    cantorSet × cantorSet ≃ₜ {p : Rn 2 | p 0 ∈ cantorSet ∧ p 1 ∈ cantorSet} where
  toFun p := ⟨!₂[p.1.val, p.2.val], p.1.property, p.2.property⟩
  invFun p := (⟨p.val 0, p.property.1⟩, ⟨p.val 1, p.property.2⟩)
  left_inv _ := rfl
  right_inv p := Subtype.ext (ConnectedAux.eta p.val)
  continuous_toFun := (ConnectedAux.pair.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun :=
    (((ConnectedAux.coord 0).comp continuous_subtype_val).subtype_mk _).prodMk
      (((ConnectedAux.coord 1).comp continuous_subtype_val).subtype_mk _)

theorem exercise_13_6_42 :
    Nonempty (CantorMiddleThirdSet ≃ₜ
      {p : Rn 2 | p 0 ∈ CantorMiddleThirdSet ∧ p 1 ∈ CantorMiddleThirdSet}) := by
  obtain ⟨h, _⟩ := note_327
  exact ⟨h.symm.trans planarCantorProduct⟩

abbrev CantorSetHomeomorphicToItsPlanarSquare := exercise_13_6_42

/-- A separate carrier keeps the series metric distinct from the product
topology until the compatibility proof below. -/
structure WeightedBits where
  digit : ℕ → Bool

private def bitReal (b : Bool) : ℝ := if b then 1 else 0

private def bitTerm (x y : WeightedBits) (k : ℕ) : ℝ :=
  |bitReal (x.digit k) - bitReal (y.digit k)| / 2 ^ k

def exercise_13_6_43_definition (x y : WeightedBits) : ℝ :=
  ∑' k : ℕ, |bitReal (x.digit k) - bitReal (y.digit k)| / 2 ^ k

abbrev WeightedBinaryDistance := exercise_13_6_43_definition

private theorem bitTerm_nonneg (x y : WeightedBits) (k : ℕ) : 0 ≤ bitTerm x y k := by
  unfold bitTerm
  positivity

private theorem bitTerm_eq (x y : WeightedBits) (k : ℕ) :
    bitTerm x y k = if x.digit k = y.digit k then 0 else 1 / 2 ^ k := by
  unfold bitTerm
  cases x.digit k <;> cases y.digit k <;> norm_num [bitReal]

private theorem bitTerm_bound (x y : WeightedBits) (k : ℕ) :
    bitTerm x y k ≤ (1 / 2 : ℝ) ^ k := by
  rw [bitTerm_eq, div_pow, one_pow]
  split
  · positivity
  · exact le_rfl

private theorem bitTerm_summable (x y : WeightedBits) : Summable (bitTerm x y) :=
  Summable.of_nonneg_of_le (bitTerm_nonneg x y) (bitTerm_bound x y) summable_geometric_two

private theorem disagreement_cost {x y : WeightedBits} {k : ℕ}
    (hk : x.digit k ≠ y.digit k) : 1 / 2 ^ k ≤ WeightedBinaryDistance x y := by
  have h := (bitTerm_summable x y).le_tsum k (fun i _ => bitTerm_nonneg x y i)
  rw [bitTerm_eq x y k, if_neg hk] at h
  exact h

theorem exercise_13_6_43_a : Nonempty WeightedBits ∧ MetricLaws WeightedBinaryDistance := by
  refine ⟨⟨⟨fun _ => false⟩⟩, ?_⟩
  change MetricLaws (fun x y => ∑' k, bitTerm x y k)
  refine ⟨fun x y => tsum_nonneg (bitTerm_nonneg x y), ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have he : x.digit = y.digit := by
        funext k
        by_contra hk
        exact (show (0 : ℝ) < 1 / 2 ^ k by positivity).not_ge
          ((disagreement_cost hk).trans_eq h)
      cases x
      cases y
      exact congrArg WeightedBits.mk he
    · rintro rfl
      simp [bitTerm]
  · intro x y
    exact tsum_congr fun k => by rw [bitTerm, bitTerm, abs_sub_comm]
  · intro x y z
    rw [← (bitTerm_summable x z).tsum_add (bitTerm_summable z y)]
    refine (bitTerm_summable x y).tsum_le_tsum (fun k => ?_)
      ((bitTerm_summable x z).add (bitTerm_summable z y))
    change bitTerm x y k ≤ bitTerm x z k + bitTerm z y k
    simp only [bitTerm, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa only [Real.dist_eq] using
      dist_triangle (bitReal (x.digit k)) (bitReal (z.digit k)) (bitReal (y.digit k))

abbrev BinarySeriesSatisfiesMetricLaws := exercise_13_6_43_a

instance : MetricSpace WeightedBits := metricOfLaws exercise_13_6_43_a.2

theorem exercise_13_6_43_b_forward (x y : WeightedBits) (n : ℕ)
    (h : ∀ k ≤ n, x.digit k = y.digit k) : dist x y ≤ 1 / 2 ^ n := by
  have hs : Summable (fun k : ℕ => if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ k else 0) := by
    simpa only [← piecewise_eq_indicator, one_div] using!
      summable_geometric_two.indicator {k | n + 1 ≤ k}
  calc
    dist x y = ∑' k, bitTerm x y k := rfl
    _ ≤ ∑' k : ℕ, if n + 1 ≤ k then (2 : ℝ)⁻¹ ^ k else 0 := by
      refine (bitTerm_summable x y).tsum_le_tsum (fun k => ?_) hs
      by_cases hk : n + 1 ≤ k
      · rw [if_pos hk]
        simpa only [one_div] using bitTerm_bound x y k
      · rw [if_neg hk, bitTerm_eq, if_pos (h k (by omega))]
    _ = 1 / 2 ^ n := by
      rw [tsum_geometric_inv_two_ge, pow_succ, ← mul_assoc, mul_comm (2 : ℝ),
        mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one, inv_pow, one_div]

abbrev AgreementThroughIndexBoundsSeriesDistance := exercise_13_6_43_b_forward

theorem exercise_13_6_43_b_counterexample (n : ℕ) :
    ∃ x y : WeightedBits, dist x y = 1 / 2 ^ n ∧ x.digit n ≠ y.digit n := by
  let x : WeightedBits := ⟨fun _ => false⟩
  let y : WeightedBits := ⟨fun k => decide (k = n)⟩
  refine ⟨x, y, ?_, by simp [x, y]⟩
  change (∑' k, bitTerm x y k) = _
  rw [tsum_eq_single n]
  · simp [bitTerm_eq, x, y]
  · intro k hk
    simp [bitTerm_eq, x, y, hk]

abbrev SingleDisagreementAttainsDistanceThreshold := exercise_13_6_43_b_counterexample

theorem exercise_13_6_43_b_corrected (x y : WeightedBits) (n : ℕ) :
    (dist x y < 1 / 2 ^ n → ∀ k ≤ n, x.digit k = y.digit k) ∧
    (dist x y ≤ 1 / 2 ^ n → ∀ k < n, x.digit k = y.digit k) := by
  constructor
  · intro hd k hk
    by_contra h
    exact hd.not_ge ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)).trans (disagreement_cost h))
  · intro hd k hk
    by_contra h
    exact (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hk)).not_ge
      ((disagreement_cost h).trans hd)

abbrev StrictDistanceOrStrictPrefixGivesAgreement := exercise_13_6_43_b_corrected

private def bitsEquiv : (ℕ → Bool) ≃ WeightedBits where
  toFun := WeightedBits.mk
  invFun := WeightedBits.digit
  left_inv _ := rfl
  right_inv _ := rfl

private theorem continuousBits : Continuous bitsEquiv := by
  rw [continuous_iff_continuous_dist]
  let F (k : ℕ) (p : (ℕ → Bool) × (ℕ → Bool)) := bitTerm (bitsEquiv p.1) (bitsEquiv p.2) k
  have hv : Continuous bitReal := continuous_of_discreteTopology
  refine continuous_tsum (f := F) (fun k => ?_) summable_geometric_two (fun k p => ?_)
  · change Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) =>
      |bitReal (p.1 k) - bitReal (p.2 k)| / 2 ^ k)
    exact ((hv.comp ((continuous_apply k).comp continuous_fst)).sub
      (hv.comp ((continuous_apply k).comp continuous_snd))).abs.div_const _
  · rw [Real.norm_eq_abs, abs_of_nonneg (bitTerm_nonneg _ _ _)]
    exact bitTerm_bound _ _ _

theorem note_328 :
    ∃ h : WeightedBits ≃ₜ cantorSet, ∀ x,
      (h x).val = Real.ofDigits (fun k => cond (x.digit k) (2 : Fin 3) 0) := by
  let e := Continuous.homeoOfEquivCompactToT2 (f := bitsEquiv) continuousBits
  exact ⟨e.symm.trans cantorSetHomeomorphNatToBool.symm, fun _ => rfl⟩

abbrev DoubleEachBinaryDigitInBaseThree := note_328

theorem exercise_13_6_43_c : Nonempty (WeightedBits ≃ₜ CantorMiddleThirdSet) := by
  obtain ⟨h, _⟩ := note_328
  exact ⟨h⟩

abbrev SeriesMetricCantorSpaceHomeomorphism := exercise_13_6_43_c

theorem exercise_13_6_45_intrinsic :
    ∃ a b : CantorMiddleThirdSet, a.val = 0 ∧ b.val = 1 / 3 ∧
      ∃ h : CantorMiddleThirdSet ≃ₜ CantorMiddleThirdSet, h a = b ∧ h b = a := by
  let a : cantorSet := ⟨0, zero_mem_cantorSet⟩
  let b : cantorSet := ⟨1 / 3, Chapter06.p387_l22.1 (Chapter06.p387_l22.2 []).1⟩
  let e := cantorSetHomeomorphNatToBool
  let swapDigits : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    Homeomorph.piCongrRight fun k => Homeomorph.ofDiscrete (Equiv.swap (e a k) (e b k))
  have ha : swapDigits (e a) = e b := funext fun k => Equiv.swap_apply_left _ _
  have hb : swapDigits (e b) = e a := funext fun k => Equiv.swap_apply_right _ _
  refine ⟨a, b, rfl, rfl, e.trans (swapDigits.trans e.symm), ?_, ?_⟩
  · change e.symm (swapDigits (e a)) = b
    rw [ha, e.symm_apply_apply]
  · change e.symm (swapDigits (e b)) = a
    rw [hb, e.symm_apply_apply]

abbrev CantorHomeomorphismExchangesZeroAndOneThird := exercise_13_6_45_intrinsic

theorem exercise_13_6_45_ambient :
    ¬ ∃ h : ℝ ≃ₜ ℝ, h '' CantorMiddleThirdSet = CantorMiddleThirdSet ∧
      h 0 = 1 / 3 ∧ h (1 / 3) = 0 := by
  rintro ⟨h, him, h₀, h₁⟩
  rcases h.continuous.strictMono_of_inj h.injective with hm | hm
  · linarith [hm (by norm_num : (0 : ℝ) < 1 / 3)]
  · have ht : (2 / 3 : ℝ) ∈ cantorSet := Chapter06.p387_l22.1 (Chapter06.p387_l22.2 []).2
    have ht' : h (2 / 3) ∈ CantorMiddleThirdSet := him ▸ mem_image_of_mem h ht
    linarith [(cantorSet_subset_unitInterval ht').1,
      hm (by norm_num : (1 / 3 : ℝ) < 2 / 3)]

abbrev NoAmbientCantorExchangeOfZeroAndOneThird := exercise_13_6_45_ambient

end Bruckner.ElementaryRealAnalysis.Chapter13
