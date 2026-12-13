import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTests

/-! §§3.6.5–3.6.6. Ratio and root limits, including the borderline cases. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter PositiveTest
open scoped Topology
noncomputable section

namespace PositiveTest

lemma ratio_index : Tendsto (ratio index) atTop (𝓝 1) := by
  have h := tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 1 (d := 1) one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun n => by
    unfold ratio index
    push_cast
    ring)

def centralInv (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial (2*n) : ℝ)

lemma central_pos (n : ℕ) : 0 < centralInv n := by
  unfold centralInv
  exact div_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma central_ratio (n : ℕ) :
    ratio centralInv n = (1 + 1 * n) / (2 + 4 * (n : ℝ)) := by
  have hn : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hm : 0 < (Nat.factorial (2*n) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold ratio centralInv
  rw [show 2 * (n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
    Nat.factorial_succ (2*n), Nat.factorial_succ n]
  push_cast
  field_simp
  ring

lemma root_pow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    root a n ^ (n+1) = a n := by
  unfold root
  rw [show index n = ((n+1 : ℕ) : ℝ) by simp [index]]
  exact Real.rpow_inv_natCast_pow (ha n) (Nat.succ_ne_zero _)

lemma pow_root {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (n+1)) ^ (index n)⁻¹ = x := by
  rw [show index n = ((n+1 : ℕ) : ℝ) by simp [index]]
  exact Real.pow_rpow_inv_natCast hx (Nat.succ_ne_zero _)

lemma constant_diverges : ¬ Conv (fun _ => 1) := by
  exact theorem_3_18 fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end PositiveTest

theorem p170_l17 :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n ∧ 0 < b n) ∧
      Tendsto (ratio a) atTop (𝓝 1) ∧ Tendsto (ratio b) atTop (𝓝 1) ∧ Conv a ∧ ¬ Conv b := by
  refine ⟨fun n => 1 / index n ^ 2, fun _ => 1,
    fun n => by have := index_pos n; constructor <;> positivity, ?_, ?_, square,
    constant_diverges⟩
  · have h := (ratio_index.pow 2).inv₀ (by norm_num)
    rw [one_pow, inv_one] at h
    exact h.congr' (Eventually.of_forall fun n => by
      simp only [ratio, div_pow, one_div, inv_div, inv_div_inv])
  · unfold ratio
    simp only [div_one]
    exact tendsto_const_nhds

abbrev RatioOneBothOutcomes := p170_l17

theorem example_3_29 :
    Tendsto (ratio centralInv) atTop (𝓝 (1 / 4)) ∧ Conv centralInv ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => centralInv n / (1/4 + ε)^n) atTop (𝓝 0) := by
  have h : Tendsto (ratio centralInv) atTop (𝓝 (1/4)) := by
    exact (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 2 1 (d := 4)
      (by norm_num)).congr' (Eventually.of_forall fun n => (central_ratio n).symm)
  refine ⟨h, theorem_3_28 central_pos h (by norm_num), ?_⟩
  intro ε hε
  let r := 1/4 + ε
  have hr : 0 < r := by unfold r; positivity
  apply p162_l09
  apply theorem_3_28 (l := (1/4)/r) (fun n => div_pos (central_pos n) (pow_pos hr n))
  · refine (h.div_const r).congr' (Eventually.of_forall fun n => ?_)
    simp only [ratio, pow_succ]
    have := central_pos n
    field_simp
  · exact (div_lt_one hr).mpr (lt_add_of_pos_right _ hε)

abbrev InverseCentralBinomialDecay := example_3_29

theorem p171_l14 {a : ℕ → ℝ} {c r : ℝ} (ha : ∀ n, 0 ≤ a n) (hc : 0 < c)
    (hr : 0 ≤ r) (h : ∀ n, a n ≤ c * r^(n+1)) :
    (∀ n, root a n ≤ c ^ (index n)⁻¹ * r) ∧
      Tendsto (fun n => c ^ (index n)⁻¹) atTop (𝓝 1) := by
  constructor
  · intro n
    have hle := Real.rpow_le_rpow (ha n) (h n) (inv_nonneg.mpr (index_pos n).le)
    rwa [Real.mul_rpow hc.le (pow_nonneg hr _), pow_root hr n] at hle
  · simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow index_inv
      (Or.inl hc.ne')

abbrev RootOfGeometricMajorant := @p171_l14

theorem theorem_3_30 {a : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hl : Tendsto (root a) atTop (𝓝 l)) (hlt : l < 1) : Conv a := by
  obtain ⟨r, h1, h2⟩ := exists_between hlt
  have hn (n : ℕ) : 0 ≤ root a n := Real.rpow_nonneg (ha n) _
  have hr := (ge_of_tendsto' hl hn).trans h1.le
  have hg : Summable (fun n : ℕ => r^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr h2)
  refine p163_l39 ?_ (of_summable hg)
  filter_upwards [hl.eventually_le_const h1] with n h
  exact ⟨ha n, (root_pow ha n).symm.le.trans (pow_le_pow_left₀ (hn n) h _)⟩

abbrev CauchyRootTest := @theorem_3_30

theorem p172_l06 {a : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hl : Tendsto (root a) atTop (𝓝 l)) (hlt : 1 < l) :
    Tendsto a atTop atTop ∧ ¬ Conv a := by
  obtain ⟨r, h1, h2⟩ := exists_between hlt
  have ht : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_pow_atTop_atTop_of_one_lt h1).comp (tendsto_add_atTop_nat 1))
    filter_upwards [hl.eventually_const_le h2] with n hn
    exact (pow_le_pow_left₀ (zero_le_one.trans h1.le) hn (n+1)).trans_eq (root_pow ha n)
  exact ⟨ht, theorem_3_18 (not_tendsto_nhds_of_tendsto_atTop ht 0)⟩

abbrev RootAboveOneGrowth := @p172_l06

theorem p172_l08 :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n ∧ 0 < b n) ∧
      Tendsto (root a) atTop (𝓝 1) ∧ Tendsto (root b) atTop (𝓝 1) ∧ Conv a ∧ ¬ Conv b := by
  refine ⟨fun n => 1 / index n ^ 2, fun _ => 1,
    fun n => by have := index_pos n; constructor <;> positivity, ?_, ?_, square,
    constant_diverges⟩
  · have h := (index_root.pow 2).inv₀ (by norm_num)
    rw [one_pow, inv_one] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [root]
    rw [one_div, Real.inv_rpow (sq_nonneg _) _, sq (index n),
      Real.mul_rpow (index_pos n).le (index_pos n).le, sq]
  · unfold root
    simp only [Real.one_rpow]
    exact tendsto_const_nhds

abbrev RootOneBothOutcomes := p172_l08

theorem example_3_31 {x : ℝ} (hx : 0 < x) :
    Tendsto (root (fun n => index n * x^(n+1))) atTop (𝓝 x) ∧
    Tendsto (ratio (fun n => index n * x^(n+1))) atTop (𝓝 x) ∧
    (Conv (fun n : ℕ => n * x^n) ↔ x < 1) := by
  have ht : Tendsto (root (fun n => index n * x^(n+1))) atTop (𝓝 x) := by
    have h := index_root.mul_const x
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    unfold root
    rw [Real.mul_rpow (index_pos n).le (pow_pos hx _).le, pow_root hx.le]
  have hr : Tendsto (ratio (fun n => index n * x^(n+1))) atTop (𝓝 x) := by
    have h := ratio_index.mul_const x
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have := index_pos n
    simp only [ratio]
    rw [pow_succ x (n+1)]
    field_simp
  refine ⟨ht, hr, ?_⟩
  unfold Conv
  rw [theorem_3_11 _ 1]
  have he : (fun n : ℕ => ((1+n : ℕ) : ℝ) * x^(1+n)) =
      (fun n : ℕ => index n * x^(n+1)) := by
    funext n
    simp [Nat.add_comm 1 n, index]
  rw [he]
  have hn (n : ℕ) := mul_nonneg (index_pos n).le (pow_pos hx (n+1)).le
  refine ⟨fun h => ?_, theorem_3_30 hn ht⟩
  rcases lt_trichotomy x 1 with hlt | h1 | hgt
  · exact hlt
  · subst x
    simp only [one_pow, mul_one] at h
    exact (not_tendsto_nhds_of_tendsto_atTop index_top 0 (p162_l09 h)).elim
  · exact ((p172_l06 hn ht hgt).2 h).elim

abbrev WeightedGeometricBothTests := @example_3_31

end

end Bruckner.ElementaryRealAnalysis.Chapter03
