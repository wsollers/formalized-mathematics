import Tao.Analysis1.Chapter05.Sequences

/-! §5.2. The relation is defined on arbitrary streams before restricting to Cauchy ones. -/

namespace Tao.Analysis1.Chapter05
open Chapter04

-- 117:31-39 Positive rational tolerance at every matching index.
def definition_5_2_1 (e : ℚ) (a b : StreamQ) := 0 < e ∧ ∀ n, |a n - b n| ≤ e

abbrev StreamsClose := definition_5_2_1

-- 117:40-118:6 The signed streams agree to a tenth, though each has large oscillation.
theorem example_5_2_2 :
    StreamsClose 0.1 signs (fun n => 1.1 * signs n) ∧ ¬Steady 0.1 signs ∧
    ¬Steady 0.1 (fun n => 1.1 * signs n) := by
  refine ⟨⟨by norm_num, fun n => ?_⟩,fun h => ?_,fun h => ?_⟩
  · rw [show signs n - 1.1 * signs n = -0.1 * signs n by ring, abs_mul, signs, abs_pow]
    norm_num
  · have := h.2 0 1
    norm_num [signs] at this
  · have := h.2 0 1
    norm_num [signs] at this

abbrev CloseNotSteady := example_5_2_2

-- 118:7-19 Matching terms from some cutoff are close.
def definition_5_2_3 (e : ℚ) (a b : StreamQ) :=
  0 < e ∧ ∃ N, ∀ n ≥ N, |a n - b n| ≤ e

abbrev EventuallyClose := definition_5_2_3

-- 118:14-19 This is precisely closeness of corresponding shifted streams.
theorem definition_5_2_3_iff (e : ℚ) (a b : StreamQ) :
    EventuallyClose e a b ↔ ∃ N, StreamsClose e (fun n => a (N+n)) (fun n => b (N+n)) := by
  constructor
  · rintro ⟨p,N,h⟩
    exact ⟨N,p,fun i => h _ (Nat.le_add_right _ i)⟩
  · rintro ⟨N,p,h⟩
    exact ⟨p,N,fun n hn => by simpa [Nat.add_sub_of_le hn] using h (n-N)⟩

abbrev CloseAfterShift := definition_5_2_3_iff

-- 118:34-42 Equivalence allows a new cutoff for every positive rational tolerance.
def definition_5_2_6 (a b : StreamQ) := ∀ e : ℚ, 0 < e → EventuallyClose e a b

abbrev Equivalent := definition_5_2_6

-- 118:43-46 Positive real tolerances give the identical equivalence.
theorem remark_5_2_7 (a b : StreamQ) : Equivalent a b ↔
    ∀ e : ℝ, 0 < e → ∃ N, ∀ n ≥ N, |(a n : ℝ) - b n| ≤ e := by
  constructor
  · intro h e he
    obtain ⟨q,p,l⟩ := exists_rat_btwn he
    obtain ⟨N,H⟩ := (h q (by exact_mod_cast p)).2
    exact ⟨N,fun n hn => le_trans (by exact_mod_cast H n hn) l.le⟩
  · intro h q hq
    obtain ⟨N,H⟩ := h q (by exact_mod_cast hq)
    exact ⟨hq,N,fun n hn => by exact_mod_cast H n hn⟩

abbrev EquivalentRealBudgets := remark_5_2_7

def overOne (n : ℕ) := 1 + mesh n
def underOne (n : ℕ) := 1 - mesh n

-- 119:15-20 The two errors add, and twice the mesh at the cutoff bounds every later distance.
theorem p119_l15 (N n : ℕ) (h : N ≤ n) :
    |overOne n - underOne n| = 2 * mesh n ∧ 2 * mesh n ≤ 2 * mesh N := by
  rw [show overOne n - underOne n = 2 * mesh n by unfold overOne underOne; ring,
    abs_of_pos (mul_pos (by norm_num) (meshPos _))]
  exact ⟨rfl, by linarith [MeshDecreases.antitone h]⟩

abbrev TwiceMesh := p119_l15

-- 118:23-33 A tenth fails initially but works from the second entry, a hundredth from the third.
theorem example_5_2_5 :
    ¬StreamsClose 0.1 overOne underOne ∧
    (∀ n ≥ 1, |overOne n - underOne n| ≤ 0.1) ∧
    (∀ n ≥ 2, |overOne n - underOne n| ≤ 0.01) := by
  refine ⟨fun h => ?_,fun n hn => ?_,fun n hn => ?_⟩
  · have := h.2 0
    norm_num [overOne, underOne, mesh] at this
  · obtain ⟨e,b⟩ := TwiceMesh 1 n hn
    exact e.le.trans (b.trans (by norm_num [mesh]))
  · obtain ⟨e,b⟩ := TwiceMesh 2 n hn
    exact e.le.trans (b.trans (by norm_num [mesh]))

abbrev OverAndUnderTails := example_5_2_5

-- 119:24-27 The power of ten dominates the positive label, so the mesh is at most its reciprocal.
theorem p119_l24 (n : ℕ) : n+1 < 10^(n+1) ∧ mesh n ≤ harmonic n := by
  have h := lt_of_lt_of_le (Nat.lt_succ_self (n+1))
    ((TwoPowerInduction (n+1)).trans
      (pow_le_pow_left₀ (Nat.zero_le 2) (by decide : 2 ≤ 10) (n+1)))
  exact ⟨h,one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le)⟩

abbrev GeometricBelowHarmonic := p119_l24

-- 119:25-29 A label above the reciprocal tolerance suffices.
theorem p119_l25 (e : ℚ) (he : 0 < e) :
    ∃ N, ∀ n ≥ N, harmonic n < e ∧ mesh n < e := by
  obtain ⟨N,H⟩ := NaturalAboveRational (1/e)
  have b : harmonic N < e := (one_div_lt (by positivity) he).mpr (by linarith)
  refine ⟨N,fun n hn => ?_⟩
  have u := (ReciprocalTailBound N n hn).2.trans_lt b
  exact ⟨u,(GeometricBelowHarmonic n).2.trans_lt u⟩

abbrev SmallMeshes := p119_l25

-- 118:47-119:29 The upper and lower decimal approximations to one are equivalent without logarithms.
theorem proposition_5_2_8 : Equivalent overOne underOne := by
  intro e he
  obtain ⟨N,h⟩ := SmallMeshes _ (half_pos he)
  refine ⟨he,N,fun n hn => ?_⟩
  rw [(TwiceMesh N n hn).1]
  linarith [(h n hn).2]

abbrev OpposingApproximations := proposition_5_2_8

-- 119:4-5 The nines truncations and the approximants from above both represent one.
theorem remark_5_2_9 : Equivalent underOne (fun _ => 1) ∧ Equivalent overOne (fun _ => 1) := by
  constructor
  · intro e he
    obtain ⟨N,H⟩ := AllNinesApproachOne.2 e he
    exact ⟨he,N,fun n hn => (H (n+1) (by omega)).2⟩
  · intro e he
    obtain ⟨N,H⟩ := SmallMeshes e he
    refine ⟨he,N,fun n hn => ?_⟩
    rw [overOne, add_sub_cancel_left, abs_of_pos (meshPos n)]
    exact (H n hn).2.le

abbrev NinesRepresentOne := remark_5_2_9

theorem swapClose {a b : StreamQ} {e : ℚ} (h : EventuallyClose e a b) :
    EventuallyClose e b a := by
  obtain ⟨p,N,H⟩ := h
  exact ⟨p,N,fun n hn => by rw [abs_sub_comm]; exact H n hn⟩

theorem equivSymm {a b : StreamQ} (h : Equivalent a b) : Equivalent b a :=
  fun e he => swapClose (h e he)

private theorem transfer {a b : StreamQ} (h : Equivalent a b) (ha : RationalCauchy a) :
    RationalCauchy b := by
  apply (AnchorCriterion b).mpr
  let A : CauSeq ℚ abs := ⟨a,(AnchorCriterion a).mp ha⟩
  apply CauSeq.of_near b A
  intro e he
  obtain ⟨N,H⟩ := (equivSymm h _ (half_pos he)).2
  exact ⟨N, fun n hn => (H n hn).trans_lt (half_lt_self he)⟩

-- 119:31-37 Equivalence preserves and reflects the Cauchy property.
theorem exercise_5_2_1 (a b : StreamQ) (h : Equivalent a b) :
    RationalCauchy a ↔ RationalCauchy b := ⟨transfer h,transfer (equivSymm h)⟩

abbrev TransferCauchy := exercise_5_2_1

private theorem liftBound {a b : StreamQ} {e : ℚ} (h : EventuallyClose e a b)
    (ha : HasBound ℕ a) : HasBound ℕ b := by
  obtain ⟨M,p,H⟩ := ha
  obtain ⟨he,N,K⟩ := swapClose h
  refine prependBound b N (e+M) (by positivity) (fun n hn => ?_)
  calc
    |b n| = |b n - a n + a n| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (K n hn) (H n))

-- 119:38-43 Closeness at even one positive scale transfers boundedness in both directions.
theorem exercise_5_2_2 (a b : StreamQ) (e : ℚ) (h : EventuallyClose e a b) :
    HasBound ℕ a ↔ HasBound ℕ b := ⟨liftBound h,liftBound (swapClose h)⟩

abbrev TransferBoundedness := exercise_5_2_2

def upperDecimal (n : ℕ) := decimal n + mesh n

-- 117:17-20 The second decimal stream adds one unit in the last displayed place.
theorem p117_l17 :
    upperDecimal 0 = 1.5 ∧ upperDecimal 1 = 1.42 ∧ upperDecimal 2 = 1.415 ∧
    upperDecimal 3 = 1.4143 ∧ upperDecimal 4 = 1.41422 := by
  obtain ⟨a,b,c,d,e⟩ := FirstFiveTruncations
  norm_num [upperDecimal, decimal, mesh, a,b,c,d,e]

abbrev UpperFiveDigits := p117_l17

-- 117:17-30 Both decimal streams are Cauchy and equivalent, using no preexisting real limit.
theorem p117_l21 :
    RationalCauchy decimal ∧ RationalCauchy upperDecimal ∧ Equivalent decimal upperDecimal := by
  have h : Equivalent decimal upperDecimal := by
    intro e he
    obtain ⟨N,H⟩ := SmallMeshes e he
    refine ⟨he,N,fun n hn => ?_⟩
    rw [upperDecimal, abs_sub_comm, add_sub_cancel_left, abs_of_pos (meshPos n)]
    exact (H n hn).2.le
  exact ⟨DecimalIsCauchy,(TransferCauchy _ _ h).mp DecimalIsCauchy,h⟩

abbrev TwoDecimalStreams := p117_l21

-- 113:28-40 The first two illustrations satisfy the criterion; neither doubling nor blinking does.
theorem p113_l28 :
    RationalCauchy decimal ∧ RationalCauchy mesh ∧
    ¬RationalCauchy (fun i => 2^i) ∧ ¬RationalCauchy blink := by
  refine ⟨DecimalIsCauchy,fun e he => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨N,H⟩ := SmallMeshes e he
    exact ⟨he,N,fun i hi j hj =>
      width (meshPos i).le (meshPos j).le (H i hi).2.le (H j hj).2.le⟩
  · obtain ⟨N,k⟩ := (TailShift _ _).mp (h 1 zero_lt_one)
    exact DoublingEscapes 1 N k
  · obtain ⟨N,H⟩ := (h (1/2) (by norm_num)).2
    have := H (2*N) (by omega) (2*N+1) (by omega)
    norm_num [blink,show 2*N % 2 = 0 by omega,show (2*N+1) % 2 ≠ 0 by omega] at this

abbrev FourCauchyTests := p113_l28

end Tao.Analysis1.Chapter05
