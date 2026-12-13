import Bruckner.ElementaryRealAnalysis.Chapter03.Rearrangements
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-! Example 3.47 and the two permutations in Exercises 3.7.1–2. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

namespace Rearrange

theorem stride {k : ℕ} (hk : 0 < k) (j : ℕ) :
    Tendsto (fun n : ℕ => k * n + j) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro n
  exact le_trans (Nat.le_mul_of_pos_left n hk) (Nat.le_add_right _ _)

/-- Complete the last, possibly incomplete block using the term limit. -/
theorem blocks {k : ℕ} (hk : 0 < k) {a : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    OrderedSum a x ↔ Tendsto (fun n => sums a (k * n)) atTop (𝓝 x) := by
  change Tendsto (sums a) atTop (𝓝 x) ↔ _
  refine ⟨fun h => h.comp (stride hk 0), fun h => ?_⟩
  have hr (j : ℕ) : Tendsto (fun n => sums a (k * n + j)) atTop (𝓝 x) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      simpa only [sums, Nat.add_succ, sum_range_succ, Function.comp_def, add_zero] using
        ih.add (ha.comp (stride hk j))
  intro U hU
  have hf : ∀ᶠ n in atTop, ∀ j ∈ range k, sums a (k * n + j) ∈ U :=
    (eventually_all_finset _).2 fun j _ => hr j hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  change ∀ᶠ n : ℕ in atTop, sums a n ∈ U
  refine eventually_atTop.2 ⟨k * N, fun n hn => ?_⟩
  have hle := (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm] : N * k ≤ n)
  simpa only [Nat.div_add_mod] using hN (n / k) hle (n % k) (mem_range.mpr (Nat.mod_lt n hk))

def oneIndex (n : ℕ) : ℕ :=
  if n % 3 = 0 then 2 * (n / 3)
  else if n % 3 = 1 then 4 * (n / 3) + 1 else 4 * (n / 3) + 3

def oneSlot (n : ℕ) : ℕ :=
  if n % 2 = 0 then 3 * (n / 2)
  else if n % 4 = 1 then 3 * (n / 4) + 1 else 3 * (n / 4) + 2

def onePositive : Equiv.Perm ℕ where
  toFun := oneIndex
  invFun := oneSlot
  left_inv n := by unfold oneIndex oneSlot; split_ifs <;> omega
  right_inv n := by unfold oneIndex oneSlot; split_ifs <;> omega

def twoIndex (n : ℕ) : ℕ :=
  if n % 3 = 2 then 2 * (n / 3) + 1
  else if n % 3 = 0 then 4 * (n / 3) else 4 * (n / 3) + 2

def twoSlot (n : ℕ) : ℕ :=
  if n % 2 = 1 then 3 * (n / 2) + 2
  else if n % 4 = 0 then 3 * (n / 4) else 3 * (n / 4) + 1

def twoPositive : Equiv.Perm ℕ where
  toFun := twoIndex
  invFun := twoSlot
  left_inv n := by unfold twoIndex twoSlot; split_ifs <;> omega
  right_inv n := by unfold twoIndex twoSlot; split_ifs <;> omega

theorem triple (a : ℕ → ℝ) (n : ℕ) :
    sums a (3 * (n + 1)) = sums a (3 * n) + a (3 * n) + a (3 * n + 1) + a (3 * n + 2) := by
  rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]
  simp only [sums, sum_range_succ]

theorem pair (a : ℕ → ℝ) (n : ℕ) :
    sums a (2 * (n + 1)) = sums a (2 * n) + a (2 * n) + a (2 * n + 1) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  simp only [sums, sum_range_succ]

theorem oneTriple (a : ℕ → ℝ) (n : ℕ) :
    sums (a ∘ onePositive) (3 * (n + 1)) =
      sums (a ∘ onePositive) (3 * n) + a (2 * n) + a (4 * n + 1) + a (4 * n + 3) := by
  have h₀ : onePositive (3 * n) = 2 * n := by
    change oneIndex _ = _
    unfold oneIndex; split_ifs <;> omega
  have h₁ : onePositive (3 * n + 1) = 4 * n + 1 := by
    change oneIndex _ = _
    unfold oneIndex; split_ifs <;> omega
  have h₂ : onePositive (3 * n + 2) = 4 * n + 3 := by
    change oneIndex _ = _
    unfold oneIndex; split_ifs <;> omega
  rw [triple]
  simp only [Function.comp_apply, h₀, h₁, h₂]

theorem twoTriple (a : ℕ → ℝ) (n : ℕ) :
    sums (a ∘ twoPositive) (3 * (n + 1)) =
      sums (a ∘ twoPositive) (3 * n) + a (4 * n) + a (4 * n + 2) + a (2 * n + 1) := by
  have h₀ : twoPositive (3 * n) = 4 * n := by
    change twoIndex _ = _
    unfold twoIndex; split_ifs <;> omega
  have h₁ : twoPositive (3 * n + 1) = 4 * n + 2 := by
    change twoIndex _ = _
    unfold twoIndex; split_ifs <;> omega
  have h₂ : twoPositive (3 * n + 2) = 2 * n + 1 := by
    change twoIndex _ = _
    unfold twoIndex; split_ifs <;> omega
  rw [triple]
  simp only [Function.comp_apply, h₀, h₁, h₂]

noncomputable abbrev H (n : ℕ) : ℝ := (-1 : ℝ) ^ n * (1 / (n + 1 : ℝ))

theorem halfBlocks (n : ℕ) :
    sums (H ∘ onePositive) (3 * n) = (1 / 2 : ℝ) * sums H (2 * n) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [oneTriple, ih, pair]
    have e (j : ℕ) : H (4 * j + 1) = -(1 / 2 : ℝ) * H (2 * j) ∧
        H (4 * j + 3) = (1 / 2 : ℝ) * H (2 * j + 1) := by
      have e₁ : (-1 : ℝ) ^ (4 * j) = 1 := by rw [pow_mul]; norm_num
      have e₂ : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      simp only [H, pow_add, e₁, e₂, Nat.cast_add, Nat.cast_mul]
      constructor <;> norm_num <;> field_simp <;> ring
    rw [(e n).1, (e n).2]
    ring

theorem half {s : ℝ} (h : OrderedSum H s) : OrderedSum (H ∘ onePositive) (s / 2) := by
  apply (blocks (k := 3) (by decide) ((null h).comp onePositive.injective.nat_tendsto_atTop)).mpr
  simp only [halfBlocks]
  rw [show s / 2 = (1 / 2 : ℝ) * s by ring]
  exact ((blocks (k := 2) (by decide) (null h)).mp h).const_mul _

theorem alternating : ∃ s, OrderedSum H s ∧ 1 / 2 < s ∧ s < 1 := by
  let u := fun n : ℕ => (1 / (n + 1) : ℝ)
  have hu : Antitone u := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  obtain ⟨s, hs⟩ := hu.tendsto_alternating_series_of_tendsto_zero
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨s, hs, lt_of_lt_of_le ?_ (hu.alternating_series_le_tendsto hs 2),
    lt_of_le_of_lt (hu.tendsto_le_alternating_series hs 1) ?_⟩ <;>
    norm_num [u, sum_range_succ]

end Rearrange

open Rearrange

theorem example_3_47 :
    ∃ s, OrderedSum H s ∧ 1 / 2 < s ∧ s < 1 ∧
      (¬ ∃ t, OrderedSum (fun n => |H n|) t) ∧
      OrderedSum (H ∘ onePositive) (s / 2) ∧ s / 2 ≠ s := by
  obtain ⟨s, hs, hlo, hhi⟩ := alternating
  refine ⟨s, hs, hlo, hhi, ?_, half hs, by linarith⟩
  intro ha
  obtain ⟨x, hx⟩ := theorem_3_48 ha
  have he := theorem_3_7 hs (show OrderedSum H x from hx (Equiv.refl ℕ))
  have hf := theorem_3_7 (half hs) (hx onePositive)
  linarith

abbrev HalveAlternatingHarmonicSum := example_3_47

theorem exercise_3_7_1 {s : ℝ} (h : OrderedSum H s) :
    OrderedSum (H ∘ twoPositive) (3 * s / 2) := by
  have e (n : ℕ) : sums (H ∘ twoPositive) (3 * n) =
      sums H (4 * n) + sums H (2 * n) - sums (H ∘ onePositive) (3 * n) := by
    induction n with
    | zero => simp [sums]
    | succ n ih =>
      have e₄ : sums H (4 * (n + 1)) =
          sums H (4 * n) + H (4 * n) + H (4 * n + 1) + H (4 * n + 2) + H (4 * n + 3) := by
        rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
        simp only [sums, sum_range_succ]
      rw [twoTriple, ih, e₄, pair, oneTriple]
      ring
  apply (blocks (k := 3) (by decide) ((null h).comp twoPositive.injective.nat_tendsto_atTop)).mpr
  simp only [e]
  rw [show 3 * s / 2 = s + s - s / 2 by ring]
  exact (((blocks (k := 4) (by decide) (null h)).mp h).add
    ((blocks (k := 2) (by decide) (null h)).mp h)).sub
    ((blocks (k := 3) (by decide) (null (half h))).mp (half h))

abbrev ThreeHalvesAlternatingHarmonic := @exercise_3_7_1

theorem exercise_3_7_2 (x y : ℝ) :
    OrderedSum ((fun n : ℕ => x ^ n) ∘ twoPositive) y ↔ |x| < 1 ∧ y = (1 - x)⁻¹ := by
  have value (h : |x| < 1) : OrderedSum ((fun n : ℕ => x ^ n) ∘ twoPositive) (1 - x)⁻¹ :=
    ((p195_l55 _ twoPositive _).2 (hasSum_geometric_of_abs_lt_one h)).tendsto_sum_nat
  constructor
  · intro h
    have ht := (null h).comp twoPositive.symm.injective.nat_tendsto_atTop
    have hx : |x| < 1 := tendsto_pow_atTop_nhds_zero_iff.mp (by
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using ht)
    exact ⟨hx, theorem_3_7 h (value hx)⟩
  · rintro ⟨hx, rfl⟩
    exact value hx

abbrev PermutedGeometricSum := exercise_3_7_2

theorem exercise_3_7_6 :
    let a := (fun n : ℕ => (1 / 2 : ℝ) ^ n) ∘ twoPositive
    (∃ t, OrderedSum (fun n => |a n|) t) ∧ OrderedSum a 2 ∧
      (∀ n, a (twoPositive.symm n) = (1 / 2 : ℝ) ^ n) := by
  have h := (p195_l55 _ twoPositive _).mpr hasSum_geometric_two
  exact ⟨(absolute _).mpr h.summable, h.tendsto_sum_nat, fun n => by simp⟩

abbrev UnscrambleHalvingSeries := exercise_3_7_6

/-- In ℓ² the coordinate series of the reciprocal sequence works in every
order, although the series of its lengths diverges. -/
theorem p198_l17 :
    ∃ (a : ℕ → lp (fun _ : ℕ => ℝ) 2) (s : lp (fun _ : ℕ => ℝ) 2),
      (∀ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ k ∈ range n, a (σ k)) atTop (𝓝 s)) ∧
      ¬ ∃ t, OrderedSum (fun n => ‖a n‖) t := by
  let u := fun n : ℕ => (n : ℝ)⁻¹
  have hu : Memℓp u 2 := by
    apply memℓp_gen
    refine ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).congr fun n => ?_
    simp only [u, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
      ENNReal.toReal_ofNat, Real.rpow_two, inv_pow]
  let s : lp (fun _ : ℕ => ℝ) 2 := ⟨u, hu⟩
  let a : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun n => lp.single 2 n (s n)
  have hs : HasSum a s := lp.hasSum_single (by norm_num) s
  refine ⟨a, s, fun σ => (σ.hasSum_iff.mpr hs).tendsto_sum_nat, ?_⟩
  rintro ⟨t, ht⟩
  have hn : Summable (fun n => ‖a n‖) :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun n => norm_nonneg (a n)) t).mpr ht).summable
  apply Real.not_summable_natCast_inv
  refine hn.congr fun n => ?_
  dsimp only [a]
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  change ‖(n : ℝ)⁻¹‖ = _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

abbrev UnconditionalNotAbsoluteInHilbertSpace := p198_l17

end Bruckner.ElementaryRealAnalysis.Chapter03
