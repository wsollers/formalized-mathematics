import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! §5.10.6. The inverse is prescribed only on the image of the half-line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Filter Finset
open Set (InvOn)
open scoped Topology

/-- Translation by one leaves the first argument of the inverse outside its domain. -/
theorem exercise_5_10_6_counterexample :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ici 1) ∧ (∀ x ∈ Set.Ici 1, 0 < f x) ∧
      StrictMonoOn f (Set.Ici 1) ∧ Tendsto f atTop atTop ∧ 1 < f 1 ∧
      1 ∉ f '' Set.Ici 1 := by
  refine ⟨fun x => x + 1, (continuous_id.add continuous_const).continuousOn, ?_, ?_,
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id,
    by norm_num, ?_⟩
  · intro x hx
    change 1 ≤ x at hx
    change 0 < x + 1
    linarith
  · intro x hx y hy hxy
    change x + 1 < y + 1
    linarith
  · rintro ⟨x, hx, he⟩
    change 1 ≤ x at hx
    change x + 1 = 1 at he
    linarith

abbrev InverseSeriesFirstArgumentMissing := exercise_5_10_6_counterexample

theorem exercise_5_10_6_inverse {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 1))
    (hm : StrictMonoOn f (Set.Ici 1)) (ht : Tendsto f atTop atTop) :
    f '' Set.Ici 1 = Set.Ici (f 1) ∧
      ∃ g : ℝ → ℝ, Set.InvOn g f (Set.Ici 1) (Set.Ici (f 1)) := by
  have he := hc.image_Ici_of_monotoneOn hm.monotoneOn ht
  refine ⟨he, Function.invFunOn f (Set.Ici 1), ?_⟩
  rw [← he]
  exact hm.injOn.bijOn_image.invOn_invFunOn

abbrev IncreasingHalfLineInverseExists := @exercise_5_10_6_inverse

private noncomputable def inverseCell (a y : ℝ) : ℝ :=
  if a ≤ y then 1 / (y * (y + 1)) else 0

private theorem inverseCell_nonneg (a : ℝ) (k : ℕ) : 0 ≤ inverseCell a ((k : ℝ) + 1) := by
  unfold inverseCell
  split <;> positivity

/-- A row starts at the first positive integer at least `a`, then telescopes. -/
private theorem inverseRow (a : ℝ) (ha : 0 < a) :
    HasSum (fun k : ℕ => inverseCell a ((k : ℝ) + 1)) (1 / (⌈a⌉₊ : ℝ)) := by
  let u := fun k : ℕ => 1 / ((max ⌈a⌉₊ (k + 1) : ℕ) : ℝ)
  have step (k : ℕ) : inverseCell a ((k : ℝ) + 1) = u k - u (k + 1) := by
    have cut : a ≤ (k : ℝ) + 1 ↔ ⌈a⌉₊ ≤ k + 1 := by
      rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    by_cases h : a ≤ (k : ℝ) + 1
    · have hk := cut.mp h
      have hk' : ⌈a⌉₊ ≤ k + 1 + 1 := hk.trans (Nat.le_succ _)
      simp only [inverseCell, if_pos h, u, max_eq_right hk, max_eq_right hk',
        Nat.cast_add, Nat.cast_one]
      field_simp <;> ring
    · have hk : k + 1 < ⌈a⌉₊ := lt_of_not_ge (mt cut.mpr h)
      have hk' : k + 1 + 1 ≤ ⌈a⌉₊ := Nat.succ_le_of_lt hk
      simp only [inverseCell, if_neg h, u, max_eq_left hk.le, max_eq_left hk', sub_self]
  have h0 : u 0 = 1 / (⌈a⌉₊ : ℝ) := by
    have h : 0 + 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
    simp only [u, max_eq_left h]
  have hu : Tendsto u atTop (𝓝 0) := by
    apply (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr'
    filter_upwards [eventually_ge_atTop ⌈a⌉₊] with k hk
    have hk' : ⌈a⌉₊ ≤ k + 1 := hk.trans (Nat.le_succ k)
    simp only [u, max_eq_right hk', Nat.cast_add, Nat.cast_one]
  apply (hasSum_iff_tendsto_nat_of_nonneg (inverseCell_nonneg a) _).mpr
  simp only [step, sum_range_sub', h0]
  simpa only [sub_zero] using hu.const_sub (1 / (⌈a⌉₊ : ℝ))

/-- At height `f x`, precisely the positive integers through `⌊x⌋` contribute. -/
private theorem inverseColumn {f : ℝ → ℝ} (hm : StrictMonoOn f (Set.Ici 1))
    {x : ℝ} (hx : 1 ≤ x) :
    HasSum (fun n : ℕ => inverseCell (f ((n : ℝ) + 1)) (f x))
      ((⌊x⌋₊ : ℝ) / (f x * (f x + 1))) := by
  have hit (n : ℕ) : f ((n : ℝ) + 1) ≤ f x ↔ n < ⌊x⌋₊ := by
    have hn : (n : ℝ) + 1 ∈ Set.Ici 1 := Set.mem_Ici.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    rw [hm.le_iff_le hn (show x ∈ Set.Ici 1 from hx), ← Nat.succ_le_iff,
      Nat.le_floor_iff (zero_le_one.trans hx), Nat.cast_succ]
  have size : (∑ n ∈ range ⌊x⌋₊, inverseCell (f ((n : ℝ) + 1)) (f x)) =
      (⌊x⌋₊ : ℝ) / (f x * (f x + 1)) := by
    calc
      _ = ∑ _n ∈ range ⌊x⌋₊, 1 / (f x * (f x + 1)) := by
        refine sum_congr rfl fun n hn => ?_
        exact if_pos ((hit n).mpr (mem_range.mp hn))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [← size]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  exact if_neg fun h => hn (mem_range.mpr ((hit n).mp h))

/-- Compare only tails: the finitely many arbitrary inverse values need not be positive. -/
private theorem inverseComparison (a b : ℕ → ℝ) (c : ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ a n ∧ a n ≤ c * b n) :
    (∃ s, Chapter03.OrderedSum a s) ↔ Summable b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have bounds (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
  have ha (n : ℕ) : 0 ≤ a (N + n) := (bounds n).1.trans (bounds n).2.1
  have tail : Summable (fun n => b (N + n)) ↔ Summable b := by
    rw [show (fun n => b (N + n)) = (fun n => b (n + N)) from
      funext fun n => congrArg b (Nat.add_comm N n)]
    exact summable_nat_add_iff N
  rw [Chapter03.theorem_3_11 a N, Chapter03.Criteria.nonneg ha, ← tail]
  exact ⟨fun hs => Summable.of_nonneg_of_le (fun n => (bounds n).1)
    (fun n => (bounds n).2.1) hs, fun hs =>
      Summable.of_nonneg_of_le ha (fun n => (bounds n).2.2) (hs.mul_left c)⟩

private theorem inverseColumnBounds {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 ≤ (⌊x⌋₊ : ℝ) / (y * (y + 1)) ∧
    (⌊x⌋₊ : ℝ) / (y * (y + 1)) ≤ x / y ^ 2 ∧
    x / y ^ 2 ≤ 4 * ((⌊x⌋₊ : ℝ) / (y * (y + 1))) := by
  have hx0 := zero_le_one.trans hx
  have hy0 := zero_lt_one.trans_le hy
  have h₁ : y ^ 2 ≤ y * (y + 1) := by nlinarith
  have h₂ : y * (y + 1) ≤ 2 * y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have h₃ : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith [Nat.div_two_lt_floor hx]
  refine ⟨by positivity, div_le_div₀ hx0 (Nat.floor_le hx0) (by positivity) h₁, ?_⟩
  have hd : 0 < y * (y + 1) := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hy0 2) hd]
  calc
    x * (y * (y + 1)) ≤ (2 * (⌊x⌋₊ : ℝ)) * (2 * y ^ 2) :=
      mul_le_mul h₃ h₂ (by positivity) (by positivity)
    _ = _ := by ring

/-- Corrected 5.10.6. Any extension of the true inverse below `f 1` gives the
same convergence criterion. Both series include the term with argument one. -/
theorem exercise_5_10_6_corrected {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 1))
    (hp : ∀ x ∈ Set.Ici 1, 0 < f x) (hm : StrictMonoOn f (Set.Ici 1))
    (ht : Tendsto f atTop atTop) (hg : InvOn g f (Set.Ici 1) (Set.Ici (f 1))) :
    (∃ s, Chapter03.OrderedSum (fun k => 1 / f ((k : ℝ) + 1)) s) ↔
    (∃ t, Chapter03.OrderedSum (fun k => g ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) t) := by
  have hs : Set.SurjOn f (Set.Ici 1) (Set.Ici (f 1)) :=
    (exercise_5_10_6_inverse hc hm ht).1.symm.subset
  have hmap := hg.1.mapsTo hs
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let w := fun n k : ℕ => inverseCell (f ((n : ℝ) + 1)) ((k : ℝ) + 1)
  have hw (n k : ℕ) : 0 ≤ w n k := inverseCell_nonneg _ _
  have row (n : ℕ) : HasSum (w n) (1 / (⌈f ((n : ℝ) + 1)⌉₊ : ℝ)) :=
    inverseRow _ (hp _ (Set.mem_Ici.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))))
  have col (k : ℕ) : Summable (fun n => w n k) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht.comp htop).eventually (eventually_gt_atTop ((k : ℝ) + 1)))
    apply summable_of_ne_finset_zero (s := range N)
    intro n hn
    exact if_neg (not_le.mpr (hN n (le_of_not_gt (mt mem_range.mpr hn))))
  have left : (∃ s, Chapter03.OrderedSum (fun k => 1 / f ((k : ℝ) + 1)) s) ↔
      Summable (fun n => ∑' k, w n k) := by
    apply inverseComparison _ _ 2
    filter_upwards [(ht.comp htop).eventually (eventually_ge_atTop 1)] with n hn
    change 1 ≤ f ((n : ℝ) + 1) at hn
    have hn0 := zero_lt_one.trans_le hn
    rw [(row n).tsum_eq]
    refine ⟨by positivity, one_div_le_one_div_of_le hn0 (Nat.le_ceil _), ?_⟩
    rw [← mul_div_assoc, div_le_div_iff₀ hn0 (hn0.trans_le (Nat.le_ceil _)), one_mul, mul_one]
    linarith [Nat.ceil_lt_add_one hn0.le]
  have right : (∃ t, Chapter03.OrderedSum (fun k =>
      g ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) t) ↔ Summable (fun k => ∑' n, w n k) := by
    apply inverseComparison _ _ 4
    filter_upwards [htop.eventually (eventually_ge_atTop (f 1))] with k hk
    change (k : ℝ) + 1 ∈ Set.Ici (f 1) at hk
    have hx : 1 ≤ g ((k : ℝ) + 1) := hmap hk
    have hcol := (inverseColumn hm hx).tsum_eq
    rw [hg.2 hk] at hcol
    simp only [w, hcol]
    exact inverseColumnBounds hx (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have rows := summable_prod_of_nonneg (f := fun p : ℕ × ℕ => w p.1 p.2)
    (fun p => hw p.1 p.2)
  have cols := summable_prod_of_nonneg (f := fun p : ℕ × ℕ => w p.2 p.1)
    (fun p => hw p.2 p.1)
  rw [left, right]
  exact ⟨fun h => (cols.mp (rows.mpr ⟨fun n => (row n).summable, h⟩).prod_symm).2,
    fun h => (rows.mp (cols.mpr ⟨col, h⟩).prod_symm).2⟩

abbrev ReciprocalSeriesIffExtendedInverseSeries := @exercise_5_10_6_corrected

end Bruckner.ElementaryRealAnalysis.Chapter05
