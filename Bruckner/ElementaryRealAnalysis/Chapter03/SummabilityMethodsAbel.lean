import Bruckner.ElementaryRealAnalysis.Chapter03.SummabilityMethods
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! §3.9.2. The interior sums exist independently of the boundary limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

abbrev p214_l35 (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, a k * x ^ k

abbrev AbelTransform := p214_l35

theorem p214_l34 {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, 1 < r → ∀ᶠ n in atTop, |a (n + 1)| ≤ r * |a n|)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k => a k * x ^ k) := by
  have h0 := hx.1
  have h1 := hx.2
  let r := 2 - x
  have hr : 1 < r := by unfold r; linarith
  have hrx : r * x < 1 := by
    unfold r
    nlinarith [sq_pos_of_pos (sub_pos.mpr h1)]
  apply summable_of_ratio_norm_eventually_le hrx
  filter_upwards [ha r hr] with n hn
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  calc
    _ ≤ r * |a n| * x ^ (n + 1) := mul_le_mul_of_nonneg_right hn (pow_nonneg h0 _)
    _ = _ := by rw [pow_succ]; ring

abbrev InteriorConvergenceFromRatioGrowth := @p214_l34

theorem p215_l05 (a : ℕ → ℝ) (x : ℝ) :
    OrderedSum (fun k => a k * (1 : ℝ) ^ k) x ↔ OrderedSum a x := by
  simp

abbrev DampingAtOnePreservesSeries := p215_l05

def definition_3_57 (a : ℕ → ℝ) (A : ℝ) : Prop :=
  (∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun k => a k * x ^ k)) ∧
    Tendsto (AbelTransform a) (𝓝[<] 1) (𝓝 A)

abbrev AbelSum := definition_3_57

namespace SummationMethods

theorem eventuallyInterior : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ico (0 : ℝ) 1 := by
  rw [← nhdsWithin_Ico_eq_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
  exact self_mem_nhdsWithin

theorem normInterior {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : ‖x‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

theorem fromLeft : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := by
  exact tendsto_id.mono_left nhdsWithin_le_nhds

theorem realNorms {a : ℕ → ℝ} (ha : Summable a) : Summable (fun i => ‖a i‖) := by
  simpa only [Real.norm_eq_abs] using ha.abs

end SummationMethods

open SummationMethods

theorem p215_l19 (a : ℕ → ℝ) (A : ℝ) :
    AbelSum a A ↔ ∃ F : ℝ → ℝ,
      (∀ x ∈ Set.Ico (0 : ℝ) 1, OrderedSum (fun k => a k * x ^ k) (F x)) ∧
      Tendsto F (𝓝[<] 1) (𝓝 A) := by
  constructor
  · rintro ⟨hs, hl⟩
    exact ⟨AbelTransform a, fun x hx => (hs x hx).hasSum.tendsto_sum_nat, hl⟩
  · rintro ⟨F, hs, hl⟩
    have ht (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : Summable (fun k => a k * x ^ k) := by
      obtain ⟨y, hxy, hy⟩ := exists_between hx.2
      have h0 := hx.1.trans hxy.le
      apply summable_powerSeries_of_norm_lt (f := a) (w := y) (hs y ⟨h0, hy⟩).cauchySeq
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg h0]
    refine ⟨ht, hl.congr' ?_⟩
    filter_upwards [eventuallyInterior] with x hx
    exact theorem_3_7 (hs x hx) (ht x hx).hasSum.tendsto_sum_nat

abbrev AbelByInteriorOrderedLimits := p215_l19

theorem p216_l05 {a : ℕ → ℝ} {A : ℝ} (ha : OrderedSum a A) :
    Tendsto a atTop (𝓝 0) ∧ (∃ C, ∀ k, |a k| ≤ C) ∧
      ∀ x : ℝ, |x| < 1 → Summable (fun k => a k * x ^ k) := by
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa only [sum_range_succ, add_sub_cancel_left, sub_self] using
      ((p143_l06 a A).mp ha).sub ha
  obtain ⟨C, hC⟩ := ht.abs.bddAbove_range
  refine ⟨ht, ⟨C, fun k => hC (Set.mem_range_self k)⟩, fun x hx => ?_⟩
  exact summable_powerSeries_of_norm_lt_one (f := a) ha.cauchySeq (by rwa [Real.norm_eq_abs])

abbrev OrderedSumGivesAbsoluteInteriorConvergence := @p216_l05

theorem theorem_3_58 : RegularSummationMethod AbelSum := by
  intro a A ha
  exact ⟨fun _ hx => summable_powerSeries_of_norm_lt_one (f := a) ha.cauchySeq (normInterior hx),
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha⟩

abbrev AbelMethodIsRegular := theorem_3_58

theorem p218_l39 {a b c : ℕ → ℝ} {x : ℝ}
    (hc : ∀ n, c n = ∑ i ∈ range (n + 1), a i * b (n - i))
    (ha : Summable (fun i => a i * x ^ i)) (hb : Summable (fun i => b i * x ^ i)) :
    HasSum (fun n => c n * x ^ n) (AbelTransform a x * AbelTransform b x) := by
  apply (hasSum_sum_range_mul_of_summable_norm (realNorms ha) (realNorms hb)).congr_fun
  intro n
  rw [hc, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    a i * b (n - i) * x ^ n = a i * b (n - i) * (x ^ i * x ^ (n - i)) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    _ = _ := by ring

abbrev DampedCauchyProduct := @p218_l39

theorem p216_l20 {a : ℕ → ℝ} {A x : ℝ} (ha : OrderedSum a A)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k => InclusivePrefix a k * x ^ k) (AbelTransform a x / (1 - x)) := by
  have hg : Summable (fun i : ℕ => (1 : ℝ) * x ^ i) := by
    simpa using summable_geometric_of_lt_one hx.1 hx.2
  have h := p218_l39 (a := a) (b := fun _ => 1) (c := InclusivePrefix a) (x := x)
    (fun n => by simp [InclusivePrefix, p211_l28]) ((theorem_3_58 ha).1 x hx) hg
  have he : AbelTransform (fun _ => 1) x = (1 - x)⁻¹ := by
    simp [AbelTransform, p214_l35, tsum_geometric_of_lt_one hx.1 hx.2]
  rwa [he, ← div_eq_mul_inv] at h

abbrev PrefixPowerSeriesByGeometricProduct := @p216_l20

theorem p216_l35_corrected {a : ℕ → ℝ} {A x : ℝ} (ha : OrderedSum a A)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    AbelTransform a x = (1 - x) * AbelTransform (InclusivePrefix a) x ∧
    AbelTransform a x = A + (1 - x) * AbelTransform (fun k => InclusivePrefix a k - A) x := by
  have hn : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hs := p216_l20 ha hx
  have he : HasSum (fun k => (InclusivePrefix a k - A) * x ^ k)
      (AbelTransform a x / (1 - x) - A * (1 - x)⁻¹) := by
    exact (hs.sub ((hasSum_geometric_of_lt_one hx.1 hx.2).mul_left A)).congr_fun
      (fun k => sub_mul _ _ _)
  constructor
  · change AbelTransform a x = (1 - x) * ∑' k, InclusivePrefix a k * x ^ k
    rw [hs.tsum_eq, mul_div_cancel₀ _ hn]
  · change AbelTransform a x = A + (1 - x) * ∑' k, (InclusivePrefix a k - A) * x ^ k
    rw [he.tsum_eq]
    field_simp <;> ring

abbrev AbelCenteredIdentityCorrected := @p216_l35_corrected

theorem p216_l35_counterexample :
    ∃ a : ℕ → ℝ, OrderedSum a 1 ∧ AbelTransform a 0 ≠
      1 - (1 - 0) * AbelTransform (fun k => InclusivePrefix a k - 1) 0 := by
  let a (k : ℕ) : ℝ := if k = 1 then 1 else 0
  have hz (b : ℕ → ℝ) : AbelTransform b 0 = b 0 := by
    unfold AbelTransform p214_l35
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  refine ⟨a, (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).tendsto_sum_nat, ?_⟩
  rw [hz, hz]
  norm_num [InclusivePrefix, p211_l28, a]

abbrev AbelCenteredMinusSignFails := p216_l35_counterexample

theorem p217_l30 {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ k) (1 / (1 + x)) := by
  have h := hasSum_geometric_of_norm_lt_one (ξ := -x) (by rw [norm_neg]; exact normInterior hx)
  rw [sub_neg_eq_add, ← one_div] at h
  exact h.congr_fun fun k => by rw [← mul_pow, neg_one_mul]

abbrev GrandiDampedSeries := @p217_l30

theorem example_3_59 :
    AbelSum (fun k => (-1 : ℝ) ^ k) (1 / 2) ∧
    CesaroSum (fun k => (-1 : ℝ) ^ k) (1 / 2) ∧
    ¬ ∃ x, OrderedSum (fun k => (-1 : ℝ) ^ k) x := by
  refine ⟨⟨fun _ hx => (p217_l30 hx).summable, ?_⟩, example_3_56.2, example_3_56.1⟩
  have ht : Tendsto (fun x : ℝ => 1 / (1 + x)) (𝓝[<] 1) (𝓝 (1 / (1 + 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add fromLeft) (by norm_num)
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at ht
  exact ht.congr' (eventuallyInterior.mono fun _ hx => (p217_l30 hx).tsum_eq.symm)

abbrev AbelAndCesaroAgreeForGrandi := example_3_59

theorem theorem_3_60 {a b c : ℕ → ℝ} {A B C : ℝ}
    (hc : ∀ n, c n = ∑ i ∈ range (n + 1), a i * b (n - i))
    (ha : OrderedSum a A) (hb : OrderedSum b B) (hs : OrderedSum c C) : C = A * B := by
  have hA := theorem_3_58 ha
  have hB := theorem_3_58 hb
  refine tendsto_nhds_unique (theorem_3_58 hs).2 ((hA.2.mul hB.2).congr' ?_)
  filter_upwards [eventuallyInterior] with x hx
  exact (p218_l39 hc (hA.1 x hx) (hB.1 x hx)).tsum_eq.symm

abbrev ConvergentCauchyProductByAbelLimits := @theorem_3_60

end
end Bruckner.ElementaryRealAnalysis.Chapter03
