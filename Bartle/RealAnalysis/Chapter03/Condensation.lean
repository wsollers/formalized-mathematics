import Bartle.RealAnalysis.Chapter03.Series

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset
variable {x y : SeqR} {p : ℝ}

def condensed (x : SeqR) (n : ℕ) := (2:ℝ)^n*x (2^n)

theorem psRange (x : SeqR) (n : ℕ) : ∑ i ∈ range (n+1), x i = ps x n+x 0 := by
  rw [sum_range_succ']; rfl

-- 107:59-63 DyadicGrouping
theorem exercise_3_7_12_bounds (h : definition_3_3_1_b x) (p : ∀ n ≥ 1, 0 < x n) (n : ℕ) :
    (∑ k ∈ range (n+1), condensed x k)/2 ≤ ps x (2^n) ∧
    ps x (2^n) ≤ (∑ k ∈ range n, condensed x k)+x (2^n) := by
  have m ⦃i j : ℕ⦄ (hi : 0 < i) (e : i ≤ j) : x j ≤ x i := h hi (hi.trans_le e) e
  have l := sum_condensed_le' (f := x) (fun _ _ e => m (lt_trans zero_lt_one e)) n
  have u := le_sum_condensed m n
  have q : 1 ≤ 2^n := n.one_le_two_pow
  have e := sum_range_add_sum_Ico x (show 2 ≤ 2^n+1 by omega)
  rw [psRange x 1,psRange x (2^n),(p101_l26 x).1] at e
  have g := psRange x (2^n)
  rw [sum_range_succ] at g
  have t : ∑ k ∈ range n, condensed x (k+1) = 2*∑ k ∈ range n, 2^k • x (2^(k+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [condensed,pow_succ' (2:ℝ),nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  have b : condensed x 0 = x 1 := by simp [condensed]
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at u
  constructor
  · rw [sum_range_succ',b,t]; linarith [p 1 le_rfl]
  · unfold condensed; linarith

theorem psPositive (p : ∀ n ≥ 1, 0 ≤ x n) (n : ℕ) : 0 ≤ ps x n :=
  sum_nonneg fun i _ => p _ (by omega)

theorem upperConverges (p : ∀ n ≥ 1, 0 ≤ x n) {M : ℝ} (t : ∀ n ≥ 1, ps x n ≤ M) :
    ordered x := ⟨_,incLim ((theorem_3_7_5 p).1.monotoneOn _) t⟩

-- 107:59-67 CauchyCondensation
theorem exercise_3_7_12 (h : definition_3_3_1_b x) (p : ∀ n ≥ 1, 0 < x n) :
    ordered x ↔ ordered (condensed x) := by
  have q (n) (_ : 1 ≤ n) : 0 ≤ condensed x n := mul_nonneg (by positivity) (p _ n.one_le_two_pow).le
  have t (n : ℕ) : ∑ k ∈ range (n+1), condensed x k = ps (condensed x) n + x 1 := by
    simp [psRange,show condensed x 0 = x 1 by simp [condensed]]
  constructor
  · rintro ⟨_,s⟩
    obtain ⟨M,_,g⟩ := theorem_3_2_2 s
    apply upperConverges q (M := 2*M)
    intro n _
    have e := (exercise_3_7_12_bounds h p n).1
    rw [t] at e
    linarith [p 1 le_rfl,(abs_le.mp (g _ n.one_le_two_pow)).2]
  rintro ⟨_,s⟩
  obtain ⟨M,_,g⟩ := theorem_3_2_2 s
  have u := fun n hn => (p n hn).le
  apply upperConverges u (M := M+2*x 1)
  intro n hn
  have e := (exercise_3_7_12_bounds h p (n+1)).2
  rw [t] at e
  apply ((theorem_3_7_5 u).1 (show n ≤ 2^(n+1) by
    exact (Nat.le_succ n).trans (show n+1 < 2^(n+1) from Nat.lt_two_pow_self).le)).trans
  linarith [(abs_le.mp (g n hn)).2,h (Set.mem_Ici.mpr le_rfl) (n+1).one_le_two_pow (n+1).one_le_two_pow]

def pTerm (p : ℝ) (n : ℕ) := 1/((n:ℝ)^p)
def dyadicRatio (p : ℝ) := 1/(2:ℝ)^(p-1)

theorem powerDecreases (hp : 0 < p) : definition_3_3_1_b (pTerm p) :=
  fun i hi j _ hij => one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _) (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hij) hp.le)
theorem powerPositive (p : ℝ) (n : ℕ) (hn : 1 ≤ n) : 0 < pTerm p n := by unfold pTerm; positivity

-- 104:12-30 DyadicPowerBlock
theorem p104_l12 (p : ℝ) : condensed (pTerm p) = fun n => dyadicRatio p^n := by
  funext n
  simp only [condensed,pTerm,dyadicRatio,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ) p,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [div_pow,div_pow]; simp [div_eq_mul_inv, mul_comm]
-- 107:68-70 CondensedPowerCriterion
theorem exercise_3_7_13 (hp : 0 < p) : ordered (pTerm p) ↔ 1 < p := by
  rw [exercise_3_7_12 (powerDecreases hp) (powerPositive p),p104_l12,
    orderedNonneg (by intros; unfold dyadicRatio; positivity),summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs,abs_of_pos (by unfold dyadicRatio; positivity : 0 < dyadicRatio p),
    dyadicRatio,div_lt_one (by positivity)]
  nth_rw 1 [← Real.rpow_zero 2]
  rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)]
  exact sub_pos

-- 104:9-32 PowerSeriesAboveOne
theorem example_3_7_6_d (hp : 1 < p) : ordered (pTerm p) :=
  (exercise_3_7_13 (zero_lt_one.trans hp)).mpr hp
-- 103:52-104:4 ReciprocalSquareSeries
theorem example_3_7_6_c : ordered (fun n => 1/(n:ℝ)^2) := by
  obtain ⟨a,ha⟩ := exercise_3_3_12.2.2.2
  refine ⟨a, ?_⟩
  change Lim (fun n => ∑ i ∈ range n, 1/((i+1:ℕ):ℝ)^2) a
  simpa only [Nat.cast_add,Nat.cast_one] using ha

-- 103:63-104:4 FirstPowerBlockEquality
theorem p103_l63_counterexample (p : ℝ) : ps (pTerm p) (2^1-1) = ∑ i ∈ range 1, dyadicRatio p^i := by
  norm_num [ps,definition_3_7_1,pTerm]
-- 103:63-104:32 DyadicGeometricMajorant
theorem p103_l63_corrected (hp : 1 < p) (j : ℕ) (hj : 1 ≤ j) :
    let r := dyadicRatio p
    0 < r ∧ r < 1 ∧ 0 < ps (pTerm p) (2^j-1) ∧
    ps (pTerm p) (2^j-1) ≤ (∑ i ∈ range j, r^i) ∧ (∑ i ∈ range j, r^i) < 1/(1-r) := by
  intro r
  have h : 0 < p := zero_lt_one.trans hp
  have a : 0 < r := by unfold r dyadicRatio; positivity
  have b : r < 1 := (div_lt_one (by positivity : 0 < (2:ℝ)^(p-1))).mpr
    (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp))
  have w := (exercise_3_7_12_bounds (powerDecreases h) (powerPositive p) j).2
  rw [p104_l12,show ps (pTerm p) (2^j) = ps (pTerm p) (2^j-1)+pTerm p (2^j) by
    simpa [Nat.sub_add_cancel j.one_le_two_pow] using (p101_l26 (pTerm p)).2 (2^j-1)] at w
  have m := (theorem_3_7_5 (x := pTerm p) (fun _ hn => (powerPositive p _ hn).le)).1
  have e : j < 2^j := Nat.lt_two_pow_self
  refine ⟨a,b,(powerPositive p 1 le_rfl).trans_le (by rw [← (p101_l26 (pTerm p)).1]; exact m (by omega)),
    le_of_add_le_add_right w,(lt_div_iff₀ (by linarith)).mpr ?_⟩
  linarith [geom_sum_mul r j,pow_pos a j]
-- 104:34-49 PowerSeriesAtMostOne
theorem example_3_7_6_e (hp : 0 < p) (hq : p ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → 1/(n:ℝ) ≤ pTerm p n) ∧ divergent (pTerm p) ∧ ¬ definition_3_2_1 (ps (pTerm p)) := by
  have d := mt (exercise_3_7_13 hp).mp hq.not_gt
  refine ⟨fun n hn => ?_,d,mt (theorem_3_7_5 (x := pTerm p) (fun _ hn =>
    (powerPositive p _ hn).le)).2.1.mpr d⟩
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) ((Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : (1:ℝ) ≤ n) hq).trans_eq (Real.rpow_one _))

abbrev DyadicGrouping := @exercise_3_7_12_bounds
abbrev CauchyCondensation := @exercise_3_7_12
abbrev DyadicPowerBlock := @p104_l12
abbrev CondensedPowerCriterion := @exercise_3_7_13
abbrev PowerSeriesAboveOne := @example_3_7_6_d
abbrev ReciprocalSquareSeries := @example_3_7_6_c
abbrev FirstPowerBlockEquality := @p103_l63_counterexample
abbrev DyadicGeometricMajorant := @p103_l63_corrected
abbrev PowerSeriesAtMostOne := @example_3_7_6_e

end
end Bartle.RealAnalysis.Chapter03
