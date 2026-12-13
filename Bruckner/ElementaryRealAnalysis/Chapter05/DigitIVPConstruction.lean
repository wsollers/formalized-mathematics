import Bruckner.ElementaryRealAnalysis.Chapter01.Decimals
import Bruckner.ElementaryRealAnalysis.Chapter02.UpperLowerAverages
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp

/-! §5.4.1, Exercise 5.4.6. The tenths place has index zero. We first
justify reading back a decimal string, then prescribe the limiting mean
of its digits while leaving any finite initial segment intact. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Filter Set
open scoped Topology

noncomputable section

namespace DigitIVP

private theorem tail_lt_one (u : ℕ → Fin 10)
    (hu : ∀ n : ℕ, ∃ m ≥ n, (u m).val < 9) (n : ℕ) :
    Real.ofDigits (fun i => u (i + n)) < 1 := by
  obtain ⟨m, hm, hm'⟩ := hu n
  have h₉ : Real.ofDigits (fun _ => (Fin.last 9 : Fin 10)) = 1 :=
    Real.ofDigits_const_last_eq_one 9
  rw [← h₉]
  unfold Real.ofDigits
  refine Summable.tsum_lt_tsum (i := m - n) ?_ ?_
    Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro i
    unfold Real.ofDigitsTerm
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (u (i + n)).isLt))
      (by positivity)
  · simp only [Real.ofDigitsTerm, Nat.sub_add_cancel hm, Fin.val_last]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm') (by positivity)

private theorem scaled_step (u : ℕ → Fin 10) (n k : ℕ)
    (hk : (10 : ℝ) ^ n * Real.ofDigits u =
      k + Real.ofDigits (fun i => u (i + n))) :
    (10 : ℝ) ^ (n + 1) * Real.ofDigits u =
      ((10 * k + (u n).val : ℕ) : ℝ) + Real.ofDigits (fun i => u (i + (n + 1))) := by
  have hs (i : ℕ) : i + 1 + n = i + (n + 1) := by omega
  have he := Real.ofDigits_eq_sum_add_ofDigits (fun i => u (i + n)) 1
  norm_num [Real.ofDigitsTerm, hs] at he
  rw [pow_succ', mul_assoc, hk]
  push_cast
  linarith

private theorem read_back (u : ℕ → Fin 10) (hu : ∀ n : ℕ, ∃ m ≥ n, (u m).val < 9) :
    Real.digits (Real.ofDigits u) 10 = u := by
  have scaled (n : ℕ) : ∃ k : ℕ, (10 : ℝ) ^ n * Real.ofDigits u =
      k + Real.ofDigits (fun i => u (i + n)) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨10 * k + (u n).val, scaled_step u n k hk⟩
  funext n
  obtain ⟨k, hk⟩ := scaled n
  have hf : ⌊(10 : ℝ) ^ (n + 1) * Real.ofDigits u⌋₊ = 10 * k + (u n).val := by
    rw [scaled_step u n k hk]
    have hl := (Chapter01.p027_l26 (fun i => u (i + (n + 1)))).2.1
    refine (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hl)).mpr
      ⟨le_add_of_nonneg_right hl, ?_⟩
    exact add_lt_add_of_le_of_lt le_rfl (tail_lt_one u hu (n + 1))
  apply Fin.ext
  rw [Real.digits, Fin.val_ofNat, Nat.cast_ofNat, mul_comm, hf]
  omega

end DigitIVP

theorem p330_l31 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∃! u : ℕ → Fin 10, Real.ofDigits u = x ∧ ∀ n : ℕ, ∃ m ≥ n, (u m).val < 9 := by
  have hx' : x ∈ Ico 0 1 := ⟨hx.1.le, hx.2⟩
  have he := Real.ofDigits_digits (by decide : 1 < (10 : ℕ)) hx'
  refine ⟨Real.digits x 10, ⟨he, ?_⟩, ?_⟩
  · intro n
    by_contra! h
    have h₉ : (fun i => Real.digits x 10 (i + n)) = fun _ => (Fin.last 9 : Fin 10) := by
      funext i
      apply Fin.ext
      have := h (i + n) (by omega)
      rw [Fin.val_last]
      omega
    have hs := Real.ofDigits_eq_sum_add_ofDigits (Real.digits x 10) n
    rw [he, h₉, Real.ofDigits_const_last_eq_one 9, mul_one] at hs
    have hf := congrArg (fun y : ℝ => ((10 : ℕ) : ℝ) ^ n * y) hs
    rw [mul_add, Real.ofDigits_digits_sum_eq hx', mul_inv_cancel₀ (by positivity)] at hf
    exact (Nat.lt_floor_add_one _).ne hf
  · rintro u ⟨hu, h⟩
    rw [← hu, DigitIVP.read_back u h]

abbrev UniqueDecimalWithoutTrailingNines := @p330_l31

abbrev exercise_5_4_6_mean (x : ℝ) : ℕ → ℝ :=
  Chapter02.termMeans (fun i => ((Real.digits x 10 i).val : ℝ))

abbrev DecimalDigitMean := exercise_5_4_6_mean

def exercise_5_4_6 (x : ℝ) : ℝ :=
  (Chapter02.seqUpper (DecimalDigitMean x)).toReal

abbrev DigitMeanUpperLimit := exercise_5_4_6

namespace DigitIVP

-- Among the first n places reserve each positive square for zero. In
-- particular, even the construction for d = 9 is a canonical decimal.
private def freePlaces (n : ℕ) : ℕ := n - Nat.sqrt n

private def total (d : ℝ) (n : ℕ) : ℕ := ⌊d * (freePlaces n : ℝ)⌋₊

variable {d : ℝ}

private theorem total_step (hd : d ∈ Icc 0 9) (n : ℕ) :
    total d n ≤ total d (n + 1) ∧ total d (n + 1) ≤ total d n + 9 := by
  have hlo : freePlaces n ≤ freePlaces (n + 1) := by
    have : Nat.sqrt (n + 1) ≤ Nat.sqrt n + 1 := Nat.sqrt_succ_le_succ_sqrt n
    unfold freePlaces
    omega
  have hhi : freePlaces (n + 1) ≤ freePlaces n + 1 := by
    have : Nat.sqrt n ≤ Nat.sqrt (n + 1) := Nat.sqrt_le_sqrt (Nat.le_succ n)
    unfold freePlaces
    omega
  have h : (freePlaces (n + 1) : ℝ) ≤ (freePlaces n : ℝ) + 1 := by exact_mod_cast hhi
  unfold total
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlo) hd.1), ?_⟩
  rw [← Nat.floor_add_ofNat (mul_nonneg hd.1 (Nat.cast_nonneg (freePlaces n))) 9]
  apply Nat.floor_mono
  linarith [mul_le_mul_of_nonneg_left h hd.1, hd.2]

private def stream (hd : d ∈ Icc 0 9) (n : ℕ) : Fin 10 :=
  ⟨total d (n + 1) - total d n, by have := (total_step hd n).2; omega⟩

private theorem square_zero (hd : d ∈ Icc 0 9) (n : ℕ) :
    (stream hd (n ^ 2 + (n + n))).val = 0 := by
  have h : Nat.sqrt (n ^ 2 + (n + n) + 1) = n + 1 := by
    rw [show n ^ 2 + (n + n) + 1 = (n + 1) ^ 2 by ring, Nat.sqrt_eq']
  have he : freePlaces (n ^ 2 + (n + n) + 1) = freePlaces (n ^ 2 + (n + n)) := by
    unfold freePlaces
    rw [h, Nat.sqrt_add_eq' n (le_refl (n + n))]
    omega
  simp only [stream, total, he, Nat.sub_self]

private theorem stream_sum (hd : d ∈ Icc 0 9) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((stream hd i).val : ℝ)) = (total d n : ℝ) := by
  induction n with
  | zero => simp [total, freePlaces]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change (total d n : ℝ) + ((total d (n + 1) - total d n : ℕ) : ℝ) = _
    rw [Nat.cast_sub (total_step hd n).1]
    ring

private theorem squares_sparse :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / n) atTop (𝓝 0) := by
  have ht : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (k * k)).mono fun _ h => Nat.le_sqrt.mpr h
  have hu := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < (Nat.sqrt n : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hn
  change (Nat.sqrt n : ℝ) / n ≤ 1 / (Nat.sqrt n : ℝ)
  rw [div_le_div_iff₀ h hs, one_mul]
  exact_mod_cast Nat.sqrt_le n

private theorem total_limit (hd : d ∈ Icc 0 9) :
    Tendsto (fun n : ℕ => (total d n : ℝ) / n) atTop (𝓝 d) := by
  have hl : Tendsto (fun n : ℕ => d - d * ((Nat.sqrt n : ℝ) / n) - 1 / (n : ℝ))
      atTop (𝓝 d) := by
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds (x := d)).sub (squares_sparse.const_mul d)).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hf : d * ((n : ℝ) - Nat.sqrt n) - 1 < (total d n : ℝ) := by
      unfold total freePlaces
      rw [Nat.cast_sub (Nat.sqrt_le_self n)]
      exact Nat.sub_one_lt_floor _
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
    exact (Nat.floor_le (mul_nonneg hd.1 (Nat.cast_nonneg (freePlaces n)))).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n (Nat.sqrt n))) hd.1)

private theorem prefixed_limit (hd : d ∈ Icc 0 9) (u : ℕ → Fin 10) (k : ℕ)
    (hu : ∀ i, u (k + i) = stream hd i) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ((u i).val : ℝ)) / n) atTop (𝓝 d) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  let s := ∑ i ∈ Finset.range k, ((u i).val : ℝ)
  have hc := (tendsto_add_atTop_iff_nat k).mpr (tendsto_const_div_atTop_nhds_zero_nat s)
  have ht := hc.add ((total_limit hd).mul (tendsto_natCast_div_add_atTop (k : ℝ)))
  rw [mul_one, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.add_comm n k, Finset.sum_range_add]
  simp only [hu, stream_sum, Nat.cast_add, s]
  rw [add_div, add_comm (n : ℝ) (k : ℝ), ← mul_div_assoc, div_mul_cancel₀ _ hn']

theorem prescribe {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo 0 1)
    (hd : d ∈ Icc 0 9) : ∃ c ∈ Ioo a b, DigitMeanUpperLimit c = d := by
  obtain ⟨z, haz, hzb⟩ := exists_between hab
  have hz := hsub ⟨haz, hzb⟩
  have hp : 0 < min (z - a) (b - z) := lt_min (sub_pos.mpr haz) (sub_pos.mpr hzb)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (10 : ℝ)⁻¹) (by norm_num)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  change ((10 : ℝ)⁻¹) ^ k < min (z - a) (b - z) at hk
  rw [inv_pow] at hk
  let u (i : ℕ) := if i < k then Real.digits z 10 i else stream hd (i - k)
  have hu (i : ℕ) : u (k + i) = stream hd i := by
    simp [u, Nat.not_lt.mpr (Nat.le_add_right k i)]
  have hn : ∀ n : ℕ, ∃ m ≥ n, (u m).val < 9 := by
    intro n
    refine ⟨k + (n ^ 2 + (n + n)), by omega, ?_⟩
    rw [hu, square_zero]
    decide
  refine ⟨Real.ofDigits u, ?_, ?_⟩
  · have hb := Real.abs_ofDigits_sub_ofDigits_le (x := u) (y := Real.digits z 10) (n := k)
      (fun i hi => if_pos hi)
    rw [Real.ofDigits_digits (by decide : 1 < (10 : ℕ)) (show z ∈ Ico 0 1 from ⟨hz.1.le, hz.2⟩),
      Nat.cast_ofNat] at hb
    obtain ⟨hl, hr⟩ := abs_lt.mp (hb.trans_lt hk)
    have h₁ := min_le_left (z - a) (b - z)
    have h₂ := min_le_right (z - a) (b - z)
    exact ⟨by linarith, by linarith⟩
  · have hm : Tendsto (DecimalDigitMean (Real.ofDigits u)) atTop (𝓝 d) := by
      unfold DecimalDigitMean exercise_5_4_6_mean
      rw [read_back u hn]
      exact (tendsto_add_atTop_iff_nat 1).mpr (prefixed_limit hd u k hu)
    have he : Chapter02.seqUpper (DecimalDigitMean (Real.ofDigits u)) = (d : EReal) :=
      (EReal.tendsto_coe.mpr hm).limsup_eq
    rw [DigitMeanUpperLimit, exercise_5_4_6, he, EReal.toReal_coe]

abbrev PrescribeDigitMeanInInterval := @prescribe

end DigitIVP
end
end Bruckner.ElementaryRealAnalysis.Chapter05
