import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! §3.12. Monotone differences, unit fractions, subsums and binary branching. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

private theorem weightedDecreases {a : ℕ → ℝ} {s : ℝ} (ha : Antitone a)
    (hs : OrderedSum a s) :
    ∃ y, OrderedSum (fun k => ((k : ℝ) + 1) * (a k - a (k + 1))) y := by
  have hp := ha.le_of_tendsto (p149_l27 hs)
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg hp s).mpr hs
  suffices h : Summable (fun k => ((k : ℝ) + 1) * (a k - a (k + 1))) from
    ⟨_, h.hasSum.tendsto_sum_nat⟩
  apply summable_of_sum_range_le (c := s)
  · intro k
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (ha (Nat.le_succ k)))
  intro n
  have h := p130_l35 (fun _ => 1) a n
  simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ] at h
  have h₁ := sum_le_hasSum (range (n + 1)) (fun i _ => hp i) hsum
  have h₂ := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (hp n)
  linarith

theorem exercise_3_12_8 {a : ℕ → ℝ} {s : ℝ} (hm : Monotone a ∨ Antitone a)
    (hs : OrderedSum a s) :
    ∃ y, OrderedSum (fun k => ((k : ℝ) + 1) * (a k - a (k + 1))) y := by
  rcases hm with h | h
  · have hneg : OrderedSum (fun k => -a k) (-s) := by
      simpa only [neg_one_mul] using theorem_3_9 hs (-1)
    obtain ⟨y, hy⟩ := weightedDecreases (fun _ _ hij => neg_le_neg (h hij)) hneg
    refine ⟨-y, ?_⟩
    have heq (k : ℕ) : -1 * (((k : ℝ) + 1) * (-a k - -a (k + 1))) =
        ((k : ℝ) + 1) * (a k - a (k + 1)) := by ring
    simpa only [heq, show (-1 : ℝ) * y = -y by ring] using theorem_3_9 hy (-1)
  · exact weightedDecreases h hs

abbrev ConvergenceOfWeightedMonotoneDifferences := @exercise_3_12_8

/-- `m` is the last denominator already used. Choosing the least admissible
denominator strictly reduces the numerator before any cancellation. -/
private theorem unitFractionTail (a b m : ℕ) (hb : 0 < b) (hab : a ≤ b) (hm : a * m < b) :
    ∃ S : Finset ℕ, (∀ i ∈ S, m < i) ∧ (∑ i ∈ S, (i : ℚ)⁻¹) = (a : ℚ) / b := by
  induction a using Nat.strong_induction_on generalizing b m with
  | h a ih =>
    by_cases ha : a = 0
    · exact ⟨∅, by simp, by simp [ha]⟩
    have hex : ∃ t : ℕ, b ≤ a * t :=
      ⟨b, by simpa using Nat.mul_le_mul_right b (show 1 ≤ a by omega)⟩
    let t := Nat.find hex
    have ht : b ≤ a * t := Nat.find_spec hex
    have hmt : m < t := by
      by_contra! hle
      exact (not_lt_of_ge (ht.trans (Nat.mul_le_mul_left a hle))) hm
    have ht' : 0 < t := by omega
    have hmin : a * (t - 1) < b :=
      lt_of_not_ge (Nat.find_min hex (show t - 1 < t by omega))
    rw [Nat.mul_sub, Nat.mul_one] at hmin
    have hlt : a * t - b < a := by omega
    have hsmall := hlt.trans_le hab
    obtain ⟨S, hS, he⟩ := ih _ hlt (b * t) t (Nat.mul_pos hb ht')
      (hsmall.le.trans (Nat.le_mul_of_pos_right b ht')) (Nat.mul_lt_mul_of_pos_right hsmall ht')
    have hnot : t ∉ S := fun htS => (lt_irrefl t) (hS _ htS)
    refine ⟨insert t S, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hmt
      · exact hmt.trans (hS i hi)
    · rw [sum_insert hnot, he, Nat.cast_sub ht, Nat.cast_mul, Nat.cast_mul]
      have hb' : (b : ℚ) ≠ 0 := by positivity
      have ht'' : (t : ℚ) ≠ 0 := by positivity
      field_simp
      <;> ring

theorem exercise_3_12_9 (q : ℚ) (hq : 0 < q) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i) ∧ (∑ i ∈ S, (i : ℚ)⁻¹) = q := by
  have hex : ∃ n : ℕ, q ≤ harmonic (n + 1) := by
    obtain ⟨n, hn⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop (q : ℝ))).exists
    have h : (q : ℝ) ≤ (harmonic (n + 1) : ℝ) := by
      simpa only [Function.comp_apply, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Nat.cast_add, Nat.cast_one, one_div] using hn
    exact ⟨n, by exact_mod_cast h⟩
  let m := Nat.find hex
  have hu : q ≤ harmonic (m + 1) := Nat.find_spec hex
  have hl : harmonic m < q := by
    by_cases hm : m = 0
    · simpa [hm] using hq
    have h : ¬q ≤ harmonic (m - 1 + 1) := Nat.find_min hex (show m - 1 < m by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), not_le] at h
  let r := q - harmonic m
  have hr : 0 < r := sub_pos.mpr hl
  have hr' : r ≤ 1 / ((m : ℚ) + 1) := by
    rw [harmonic_succ, Nat.cast_add, Nat.cast_one] at hu
    rw [one_div]
    dsimp [r]
    linarith
  let a := r.num.toNat
  let b := r.den
  have hb : 0 < b := r.pos
  have her : (a : ℚ) / b = r := by
    have hn : (a : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hr).le
    rw [← Int.cast_natCast, hn]
    exact r.num_div_den
  have hbound : (a : ℚ) * ((m : ℚ) + 1) ≤ b := by
    rw [← her] at hr'
    simpa only [one_mul] using (div_le_div_iff₀ (by positivity : (0 : ℚ) < b)
      (by positivity : (0 : ℚ) < (m : ℚ) + 1)).mp hr'
  have hn : a * (m + 1) ≤ b := by exact_mod_cast hbound
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at her
    exact hr.ne her
  rw [Nat.mul_add, Nat.mul_one] at hn
  obtain ⟨S, hS, he⟩ := unitFractionTail a b m hb (by omega) (by omega)
  have hd : Disjoint (Icc 1 m) S :=
    disjoint_left.mpr fun i hi his => (not_lt_of_ge (mem_Icc.mp hi).2) (hS i his)
  refine ⟨Icc 1 m ∪ S, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (mem_Icc.mp hi).1
    · exact lt_of_le_of_lt (Nat.zero_le _) (hS i hi)
  · rw [sum_union hd, ← harmonic_eq_sum_Icc, he, her]
    dsimp only [r]
    ring

abbrev PositiveRationalAsDistinctUnitFractions := exercise_3_12_9

/-- Choosing zero skips an index, so this also covers finite selections. -/
theorem exercise_3_12_10 {x : ℕ → ℝ} {s : ℝ} (hp : ∀ i, 0 < x i)
    (hm : Antitone x) (hs : OrderedSum x s) :
    Set.OrdConnected {y : ℝ | ∃ u : ℕ → ℝ, (∀ i, u i = 0 ∨ u i = x i) ∧ OrderedSum u y} ↔
      ∀ n, x n ≤ s - ∑ i ∈ range (n + 1), x i := by
  let P := {y : ℝ | ∃ u : ℕ → ℝ, (∀ i, u i = 0 ∨ u i = x i) ∧ OrderedSum u y}
  let T := fun n => s - ∑ i ∈ range n, x i
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg (fun i => (hp i).le) s).mpr hs
  have hT (n : ℕ) : 0 ≤ T n :=
    sub_nonneg.mpr (sum_le_hasSum _ (fun i _ => (hp i).le) hsum)
  have hz : OrderedSum (fun _ => 0) 0 := by simp [OrderedSum, definition_3_6]
  have hb {u : ℕ → ℝ} (hu : ∀ i, u i = 0 ∨ u i = x i) (i : ℕ) : 0 ≤ u i ∧ u i ≤ x i := by
    rcases hu i with h | h <;> simp [h, (hp i).le]
  constructor
  · intro hc n
    change x n ≤ T (n + 1)
    by_contra! h
    obtain ⟨y, hty, hyx⟩ := exists_between h
    have hzero : 0 ∈ P := ⟨_, fun _ => Or.inl rfl, hz⟩
    have hall : s ∈ P := ⟨x, fun _ => Or.inr rfl, hs⟩
    have hxs := le_hasSum hsum n (fun i _ => (hp i).le)
    have hy : y ∈ P := hc.out hzero hall ⟨(hT _).trans hty.le, hyx.le.trans hxs⟩
    obtain ⟨u, hu, hy⟩ := hy
    have hu' := (hasSum_iff_tendsto_nat_of_nonneg (fun i => (hb hu i).1) y).mpr hy
    have hsmall (i : ℕ) (hi : i ∈ range (n + 1)) : u i = 0 := by
      rcases hu i with h0 | he
      · exact h0
      have hiy := le_hasSum hu' i (fun j _ => (hb hu j).1)
      rw [he] at hiy
      exact False.elim (hyx.not_ge ((hm (Nat.le_of_lt_succ (mem_range.mp hi))).trans hiy))
    have htail := (p145_l26 u (n + 1) y).mp hy
    rw [sum_eq_zero hsmall, sub_zero] at htail
    exact hty.not_ge (theorem_3_10 htail ((p145_l26 x (n + 1) s).mp hs)
      (fun i => (hb hu _).2))
  · intro cover
    have bounds {y : ℝ} (hy : y ∈ P) : 0 ≤ y ∧ y ≤ s := by
      obtain ⟨u, hu, hy⟩ := hy
      exact ⟨theorem_3_10 hz hy (fun i => (hb hu i).1),
        theorem_3_10 hy hs (fun i => (hb hu i).2)⟩
    refine ⟨?_⟩
    intro v hv w hw y hy
    let r : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) y
      (fun n z => if x n ≤ z then z - x n else z)
    have step (n : ℕ) : r (n + 1) = if x n ≤ r n then r n - x n else r n := rfl
    have hr (n : ℕ) : 0 ≤ r n ∧ r n ≤ T n := by
      induction n with
      | zero =>
        have h₀ := (bounds hv).1.trans hy.1
        have h₁ := hy.2.trans (bounds hw).2
        simpa [r, T] using And.intro h₀ h₁
      | succ n ih =>
        rw [step]
        split
        · rename_i hn
          refine ⟨sub_nonneg.mpr hn, ?_⟩
          have h := ih.2
          dsimp [T] at h ⊢
          rw [sum_range_succ]
          linarith
        · rename_i hn
          exact ⟨ih.1, (lt_of_not_ge hn).le.trans (cover n)⟩
    refine ⟨fun i => r i - r (i + 1), ?_, ?_⟩
    · intro i
      rw [step]
      split <;> simp
    · have ht : Tendsto T atTop (𝓝 0) := by
        unfold OrderedSum definition_3_6 at hs
        simpa only [T, sub_self] using hs.const_sub s
      have hlim : Tendsto r atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun i => (hr i).1) (fun i => (hr i).2)
      unfold OrderedSum definition_3_6
      simp only [sum_range_sub', show r 0 = y from rfl]
      simpa only [sub_zero] using hlim.const_sub y

abbrev SubsumIntervalIffNoTailGap := @exercise_3_12_10

theorem exercise_3_12_13 {a : ℕ → ℝ} (hp : ∀ i, 0 < a i)
    (ha : ∀ i, a i ≤ a (2 * i + 1) + a (2 * i + 2)) : ¬ ∃ s, OrderedSum a s := by
  rintro ⟨s, hs⟩
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg (fun i => (hp i).le) s).mpr hs
  have hb (n : ℕ) : a 0 + ∑ i ∈ range n, a i ≤ ∑ i ∈ range (2 * n + 1), a i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
        sum_range_succ, sum_range_succ (n := 2 * n + 1)]
      linarith [ha n]
  unfold OrderedSum definition_3_6 at hs
  have h : a 0 + s ≤ s := le_of_tendsto' (hs.const_add (a 0))
    fun n => (hb n).trans (sum_le_hasSum _ (fun i _ => (hp i).le) hsum)
  linarith [hp 0]

abbrev BinaryChildrenDominationForcesDivergence := @exercise_3_12_13

end Bruckner.ElementaryRealAnalysis.Chapter03
