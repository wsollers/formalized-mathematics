import Tao.Analysis1.Chapter07.Positive

/-! §7.3. The source sequence starts at one, the condensed one at zero. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter05 Chapter06 Finset
variable {a b : Stream}

-- 188:21-30 The sample at label 2^k has offset 2^k−1 and multiplicity 2^k.
def proposition_7_3_4_sample (a : Stream) (k : ℕ) := (2:ℝ)^k * a (2^k-1)
abbrev Condense := proposition_7_3_4_sample

-- 188:35-45 The condensed partial sum through K contains K+1 weighted samples.
def p188_l35 (a : Stream) (K : ℕ) := Prefix (Condense a) (K+1)
abbrev DyadicTotal := p188_l35

-- 189:4-9 The first sample gives the initial two-sided bound.
theorem p189_l04 (p : ∀ i, 0 ≤ a i) :
    Prefix a 1 ≤ DyadicTotal a 0 ∧ DyadicTotal a 0 ≤ 2*Prefix a 1 := by
  simp [DyadicTotal,p188_l35,Prefix,definition_7_2_2_prefix,Condense,proposition_7_3_4_sample]
  <;> linarith [p 0]
abbrev FirstDyadicBound := @p189_l04

-- 189:10-14 The next condensed term augments the existing total.
theorem p189_l10 (a : Stream) (k : ℕ) :
    DyadicTotal a (k+1) = DyadicTotal a k + (2:ℝ)^(k+1)*a (2^(k+1)-1) :=
  prefix_succ _ _
abbrev DyadicTotalStep := p189_l10

-- 189:15-27 For labels d+1 through 2d bound each term below by the last.
theorem p189_l15 (h : Antitone a) (d : ℕ) :
    Prefix a d + d*a (d*2-1) ≤ Prefix a (d*2) := by
  change (∑ i ∈ range d, a i) + _ ≤ ∑ i ∈ range (d*2), a i
  rw [show d*2=d+d by omega,sum_range_add]
  apply add_le_add_right
  calc
    _ = ∑ _i ∈ range d, a (d+d-1) := by simp
    _ ≤ _ := sum_le_sum fun i hi => h (by rw [mem_range] at hi; omega)
abbrev LowerDyadicBlock := @p189_l15

-- 189:28-39 For labels d through 2d−1 bound each term above by the first.
theorem p189_l28 (h : Antitone a) (d : ℕ) (hd : 0 < d) :
    Prefix a (d*2-1) ≤ Prefix a (d-1) + d*a (d-1) := by
  change (∑ i ∈ range (d*2-1), a i) ≤ (∑ i ∈ range (d-1), a i) + _
  rw [show d*2-1=d-1+d by omega,sum_range_add]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ range d, a (d-1) := sum_le_sum fun i _ => h (Nat.le_add_right _ i)
    _ = _ := by simp
abbrev UpperDyadicBlock := @p189_l28

-- 188:46-189:44 The two different endpoints are 2^(K+1)−1 on the left and 2^K on the right.
theorem lemma_7_3_6 (p : ∀ i, 0 ≤ a i) (h : Antitone a) (K : ℕ) :
    Prefix a (2^(K+1)-1) ≤ DyadicTotal a K ∧ DyadicTotal a K ≤ 2*Prefix a (2^K) := by
  induction K with
  | zero => simpa using p189_l04 p
  | succ k ih =>
    rw [p189_l10]
    have H := p189_l28 h (2^(k+1)) (by positivity)
    have B := p189_l15 h (2^k)
    push_cast at H B
    constructor
    · rw [pow_succ _ (k+1)]
      exact H.trans (add_le_add_left ih.1 _)
    · rw [pow_succ (2:ℕ) k,pow_succ (2:ℝ) k]
      linarith [ih.2]
abbrev DyadicSandwich := @lemma_7_3_6

-- 190:10-14 The upper sampled endpoints eventually cover every positive label.
theorem p190_l10 (K : ℕ) : K+1 ≤ 2^(K+1)-1 := by
  induction K with
  | zero => decide
  | succ k ih => rw [pow_succ _ (k+1)]; omega
abbrev DyadicCofinal := p190_l10

-- 190:4-14 Uniform upper bounds transfer both ways, using monotonicity between sampled endpoints.
theorem p190_l04 (p : ∀ i, 0 ≤ a i) (h : Antitone a) :
    (∃ M, ∀ n, Prefix a (n+1) ≤ M) ↔ (∃ M, ∀ k, DyadicTotal a k ≤ M) := by
  constructor
  · rintro ⟨M,H⟩
    exact ⟨2*M,fun k => (lemma_7_3_6 p h k).2.trans
      (mul_le_mul_of_nonneg_left ((p187_l18 p (Nat.le_succ _)).trans (H _)) (by norm_num))⟩
  · rintro ⟨M,H⟩
    exact ⟨M,fun k => (p187_l18 p (p190_l10 k)).trans ((lemma_7_3_6 p h k).1.trans (H k))⟩
abbrev DyadicUpperBounds := @p190_l04

-- 188:21-30 Condensation preserves and reflects convergence for weakly decreasing nonnegative sequences.
theorem proposition_7_3_4 (p : ∀ i, 0 ≤ a i) (h : ∀ i, a (i+1) ≤ a i) :
    SeriesConverges a ↔ SeriesConverges (Condense a) := by
  have hp (k : ℕ) : 0 ≤ Condense a k := mul_nonneg (by positivity) (p _)
  rw [proposition_7_3_1 p,proposition_7_3_1 hp]
  exact p190_l04 p (antitone_nat_of_succ_le h)
abbrev CauchyCondensation := @proposition_7_3_4

-- 188:31-34 Agreement just at dyadic labels determines convergence under the same order assumptions.
theorem remark_7_3_5 (p : ∀ i, 0 ≤ a i) (h : Antitone a) (q : ∀ i, 0 ≤ b i) (d : Antitone b)
    (eq : ∀ k : ℕ, a (2^k-1) = b (2^k-1)) : SeriesConverges a ↔ SeriesConverges b := by
  have e : Condense a = Condense b := funext fun k => congrArg ((2:ℝ)^k * ·) (eq k)
  rw [proposition_7_3_4 p (fun i => h (Nat.le_succ i)),
    proposition_7_3_4 q (fun i => d (Nat.le_succ i)),e]
abbrev DyadicDataDetermineConvergence := @remark_7_3_5

-- 190:15-18 Positive integer bases with a rational exponent, indexed from label one.
def corollary_7_3_7_terms (q : ℚ) (i : ℕ) := 1 / (((i:ℝ)+1) ^ (q:ℝ))
abbrev ReciprocalPowers := corollary_7_3_7_terms

-- 190:19-22 The rational order law makes these terms positive and decreasing.
theorem p190_l19 (q : ℚ) (hq : 0 < q) :
    (∀ i, 0 < ReciprocalPowers q i) ∧ Antitone (ReciprocalPowers q) := by
  unfold ReciprocalPowers corollary_7_3_7_terms
  refine ⟨fun i => by positivity,?_⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|lt
  · exact le_rfl
  have u := (PositiveRationalExponentOrder ((j:ℝ)+1) ((i:ℝ)+1)
    (by positivity) (by positivity) q hq).mp (by exact_mod_cast Nat.succ_lt_succ lt)
  rw [RationalPowerBridge,RationalPowerBridge] at u
  exact one_div_le_one_div_of_le (by positivity) u.le
abbrev ReciprocalPowerOrder := p190_l19

-- 190:22-34 Condensing the reciprocal power law yields a geometric progression.
theorem p190_l22 (q : ℚ) :
    Condense (ReciprocalPowers q) = fun k => ((2:ℝ)^(1-(q:ℝ)))^k := by
  funext k
  have c : (((2^k-1:ℕ):ℝ)+1) = (2:ℝ)^k := by
    exact_mod_cast Nat.sub_add_cancel (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n := k))
  unfold Condense proposition_7_3_4_sample ReciprocalPowers corollary_7_3_7_terms
  rw [c,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one,div_pow,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),mul_comm (k:ℝ) (q:ℝ)]
  ring
abbrev CondensedPowerRatio := p190_l22

-- 190:38-40 Compare the exponent 1−q with zero using only rational power laws, without logarithms.
theorem p190_l38 (q : ℚ) :
    |RationalPower 2 (by norm_num) (1-q)| < 1 ↔ 1 < q := by
  have z : RationalPower 2 (by norm_num) 0 = 1 := by
    simpa using (IntegralPowerAgreement 2 (by norm_num) 0 0).2
  have t := RationalPowersAboveOne 2 (by norm_num) 0 (1-q) (by norm_num)
  rw [z] at t
  rw [abs_of_pos (RationalPowerPositive ..)]
  exact t.trans (by constructor <;> intro h <;> linarith)
abbrev RationalThresholdWithoutLogs := p190_l38

-- 190:15-40 Exactly rational exponents strictly above one give a convergent series among positive exponents.
theorem corollary_7_3_7 (q : ℚ) (hq : 0 < q) : SeriesConverges (ReciprocalPowers q) ↔ 1 < q := by
  obtain ⟨p,d⟩ := p190_l19 q hq
  rw [proposition_7_3_4 (fun i => (p i).le) (fun i => d (Nat.le_succ i)),
    p190_l22,GeometricRadius]
  simpa only [RationalPowerBridge,Rat.cast_sub,Rat.cast_one] using p190_l38 q
abbrev PositiveRationalSeriesTest := corollary_7_3_7

def invSquare (i : ℕ) := 1 / ((i:ℝ)+1)^2

-- 190:41-45 At exponent one the series diverges, whereas reciprocal squares converge.
theorem p190_l41 : SeriesDiverges unitFrac ∧ SeriesConverges invSquare := by
  constructor
  · have eq : ReciprocalPowers 1 = unitFrac := by
      funext i
      simp [ReciprocalPowers,corollary_7_3_7_terms,unitFrac]
    rw [← eq]
    exact mt (corollary_7_3_7 1 one_pos).mp (lt_irrefl 1)
  · have eq : ReciprocalPowers 2 = invSquare := by
      funext i
      norm_num [ReciprocalPowers,corollary_7_3_7_terms,invSquare,Real.rpow_two]
    rw [← eq]
    exact (corollary_7_3_7 2 (by norm_num)).mpr (by norm_num)
abbrev HarmonicAndSquareCases := p190_l41

-- 190:46-48 Zeta here is only the value of the convergent rational-exponent series.
def remark_7_3_8 (q : ℚ) (h : SeriesConverges (ReciprocalPowers q)) :=
  SeriesValue (ReciprocalPowers q) h
abbrev RationalSeriesZeta := remark_7_3_8

end Tao.Analysis1.Chapter07
