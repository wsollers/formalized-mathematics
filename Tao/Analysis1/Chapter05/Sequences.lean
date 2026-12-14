import Tao.Analysis1.Chapter04.Decimals
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Opening examples and §5.1. The rational tail criterion does not use real limits. -/

namespace Tao.Analysis1.Chapter05
open Chapter02 Chapter04

-- 111:3-10 The Peano model exists and recursive arithmetic realizes natural addition and multiplication.
theorem p111_l03 :
    (∃ (α : Type) (z : α) (s : α → α), @PeanoLaws α z s) ∧
    ∀ a b, AddByCounting a b = a+b ∧ MultiplyByAdding a b = a*b :=
  ⟨PeanoModelExists, fun a b => ⟨CountingEqualsNatAdd a b, RepeatedAdditionEqualsNatMul a b⟩⟩

abbrev CountingSystemsRecap := p111_l03

-- 111:11-13 Formal quotients are actual divisions on the embedded integers.
abbrev p111_l12 := FormalFractionIsDivision

abbrev QuotientsRecap := p111_l12

-- 111:13-19 Unrestricted cancellation by the divisor is incompatible with annihilation by zero.
abbrev p111_l13 := NoUnrestrictedDivision

abbrev DivisionAtZeroObstruction := p111_l13

-- 111:25-31 The original difference constructor agrees with subtraction on naturals.
abbrev p111_l25 := FormalDifferenceIsSubtraction

abbrev DifferencesRecap := p111_l25

-- 112:3-10 The unit right triangle has irrational hypotenuse, uniquely specified by its square and sign.
theorem p112_l03 (c : ℝ) (hc : 0 ≤ c) (h : c^2 = 1^2 + 1^2) :
    c = Real.sqrt 2 ∧ Irrational c := by
  have e : c = Real.sqrt 2 := by
    rw [← Real.sqrt_sq hc, h]
    norm_num
  exact ⟨e, e.symm ▸ irrational_sqrt_two⟩

abbrev UnitDiagonal := p112_l03

-- 113:10-17 A rational sequence with arbitrary initial integer label.
abbrev definition_5_1_1 (m : ℤ) := Set.Ici m → ℚ

abbrev FromIndex := definition_5_1_1

-- 113:14-17 Label m+k corresponds bijectively to offset k, including negative starting labels.
def p113_l14 (m : ℤ) : ℕ ≃ Set.Ici m where
  toFun n := ⟨m + n, by simp⟩
  invFun i := (i.val - m).toNat
  left_inv n := by simp
  right_inv i := by
    have : m ≤ i.val := i.property
    apply Subtype.ext
    dsimp
    omega

abbrev SequenceLabels := p113_l14

abbrev StreamQ := ℕ → ℚ
def squares (m : ℤ) (n : ℕ) : ℚ := (((SequenceLabels m n).val : ℤ) : ℚ)^2

-- 113:18-27 Squares at offsets zero and three, and a constant stream.
theorem example_5_1_2 :
    squares 0 0 = 0 ∧ squares 0 1 = 1 ∧ squares 0 2 = 4 ∧ squares 0 3 = 9 ∧
    (∀ n : ℕ, (fun _ : ℕ => (3 : ℚ)) n = 3) ∧
    squares 3 0 = 9 ∧ squares 3 1 = 16 ∧ squares 3 2 = 25 := by
  norm_num [squares, SequenceLabels, p113_l14]

abbrev InitialSquares := example_5_1_2

-- 113:41-42 Recall the weak rational tolerance criterion under a positive budget.
theorem p113_l41 (e x y : ℚ) (he : 0 < e) : Close e x y ↔ |x-y| ≤ e :=
  ⟨fun h => h.2, fun h => ⟨he,h⟩⟩

abbrev RationalBudget := p113_l41

-- 113:43-47 All pairs in the sequence are within the same positive tolerance.
def definition_5_1_3 (e : ℚ) (a : StreamQ) :=
  0 < e ∧ ∀ i j, |a i - a j| ≤ e

abbrev Steady := definition_5_1_3

-- 114:4-9 The same criterion works at any starting label.
theorem remark_5_1_4 (m : ℤ) (a : FromIndex m) (e : ℚ) (he : 0 < e) :
    Steady e (a ∘ SequenceLabels m) ↔ ∀ i j, Close e (a i) (a j) := by
  constructor
  · intro h i j
    obtain ⟨r,rfl⟩ := (SequenceLabels m).surjective i
    obtain ⟨s,rfl⟩ := (SequenceLabels m).surjective j
    exact ⟨he,h.2 r s⟩
  · exact fun h => ⟨he, fun i j => (h (SequenceLabels m i) (SequenceLabels m j)).2⟩

abbrev SteadyFromAnyLabel := remark_5_1_4

def blink (n : ℕ) : ℚ := if n % 2 = 0 then 1 else 0
def mesh (n : ℕ) : ℚ := 1/10^(n+1)
def spike (n : ℕ) : ℚ := if n = 0 then 10 else 0
def harmonic (n : ℕ) : ℚ := 1/((n:ℚ)+1)
def decimal (n : ℕ) := LowerDecimal (n+1)

theorem meshPos (n : ℕ) : 0 < mesh n := one_div_pos.mpr (pow_pos (by norm_num) _)

-- 119:17-20 The reciprocal powers of ten strictly decrease.
theorem p119_l17 : StrictAnti mesh := by
  intro m n h
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (Nat.succ_lt_succ h))

abbrev MeshDecreases := p119_l17

theorem width {x y e : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ e) (k : y ≤ e) :
    |x-y| ≤ e := abs_le.mpr (by constructor <;> linarith)

-- 114:10-11 The binary alternation meets budget one but not one half.
theorem example_5_1_5_binary : Steady 1 blink ∧ ¬Steady (1/2) blink := by
  constructor
  · refine ⟨by norm_num, fun i j => ?_⟩
    unfold blink
    split_ifs <;> norm_num
  · intro h
    have := h.2 0 1
    norm_num [blink] at this

abbrev BinaryDiameter := example_5_1_5_binary

-- 114:11-12 The decimal mesh meets a tenth but fails a hundredth.
theorem example_5_1_5_mesh : Steady 0.1 mesh ∧ ¬Steady 0.01 mesh := by
  have b (i) : mesh i ≤ 0.1 :=
    (MeshDecreases.antitone (Nat.zero_le i)).trans (by norm_num [mesh])
  refine ⟨⟨by norm_num, fun i j => width (meshPos i).le (meshPos j).le (b i) (b j)⟩, ?_⟩
  intro h
  have := h.2 0 1
  norm_num [mesh] at this

abbrev MeshDiameter := example_5_1_5_mesh

-- 114:12-13 No fixed budget controls doubling, even after deleting a prefix.
theorem example_5_1_5_powers (e : ℚ) (N : ℕ) :
    ¬Steady e (fun i => 2^(N+i)) := by
  intro h
  obtain ⟨k,hk⟩ := NaturalAboveRational e
  have b : (k : ℚ) + 1 ≤ 2^(N+k) := by
    exact_mod_cast (show k+1 ≤ 2^(N+k) from le_trans (by omega) (TwoPowerInduction (N+k)))
  have d : (2:ℚ)^(N+(k+1)) - 2^(N+k) ≤ e := le_trans (le_abs_self _) (h.2 (k+1) k)
  rw [← Nat.add_assoc, pow_succ] at d
  linarith

abbrev DoublingEscapes := example_5_1_5_powers

-- 114:13-13 Constant twos meet every positive tolerance.
theorem example_5_1_5_constant (e : ℚ) (he : 0 < e) : Steady e (fun _ => 2) :=
  ⟨he, fun _ _ => by simpa using he.le⟩

abbrev TwosSteady := example_5_1_5_constant

-- 114:14-21 A lone ten fixes the global threshold although all subsequent terms vanish.
theorem p114_l14 (e : ℚ) :
    (Steady e spike ↔ 10 ≤ e) ∧ ∀ n, spike (n+1) = 0 := by
  refine ⟨⟨fun h => ?_, fun h => ⟨by linarith, fun i j => ?_⟩⟩, by simp [spike]⟩
  · simpa [spike] using h.2 0 1
  · unfold spike
    split_ifs <;> norm_num <;> linarith

abbrev SpikeThreshold := p114_l14

-- 114:22-33 A single natural cutoff suffices for every pair in the tail.
def definition_5_1_6 (e : ℚ) (a : StreamQ) :=
  0 < e ∧ ∃ N, ∀ i ≥ N, ∀ j ≥ N, |a i - a j| ≤ e

abbrev TailSteady := definition_5_1_6

-- 114:29-33 The pair criterion is steadiness after a shift.
theorem p114_l29 (e : ℚ) (a : StreamQ) :
    TailSteady e a ↔ ∃ N, Steady e (fun i => a (N+i)) := by
  constructor
  · rintro ⟨he,N,h⟩
    exact ⟨N,he,fun i j => h _ (Nat.le_add_right _ i) _ (Nat.le_add_right _ j)⟩
  · rintro ⟨N,he,h⟩
    refine ⟨he,N,fun i hi j hj => ?_⟩
    simpa [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] using h (i-N) (j-N)

abbrev TailShift := p114_l29

-- 115:37-116:6 Reciprocals from label N+1 are positive and no larger than its reciprocal.
theorem p115_l37 (N n : ℕ) (h : N ≤ n) :
    0 < harmonic n ∧ harmonic n ≤ harmonic N := by
  unfold harmonic
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by gcongr)⟩

abbrev ReciprocalTailBound := p115_l37

-- 114:34-37 Reciprocals fail a global tenth, but label ten starts a suitable tail.
theorem example_5_1_7_reciprocal :
    ¬Steady 0.1 harmonic ∧ Steady 0.1 (fun n => harmonic (9+n)) ∧ TailSteady 0.1 harmonic := by
  have b : Steady 0.1 (fun n => harmonic (9+n)) := by
    refine ⟨by norm_num, fun i j => ?_⟩
    obtain ⟨p,u⟩ := ReciprocalTailBound 9 (9+i) (by omega)
    obtain ⟨q,v⟩ := ReciprocalTailBound 9 (9+j) (by omega)
    exact (width p.le q.le u v).trans (by norm_num [harmonic])
  refine ⟨fun h => ?_, b, (TailShift _ _).mpr ⟨9,b⟩⟩
  have := h.2 0 1
  norm_num [harmonic] at this

abbrev TenthsAfterTen := example_5_1_7_reciprocal

-- 114:37-38 Deleting just the first term works for every positive budget.
theorem example_5_1_7_spike (e : ℚ) (he : 0 < e) :
    (e < 10 → ¬Steady e spike) ∧ TailSteady e spike := by
  refine ⟨fun h k => h.not_ge ((SpikeThreshold e).1.mp k), he, 1, ?_⟩
  intro i hi j hj
  simpa [spike, show i ≠ 0 by omega, show j ≠ 0 by omega] using he.le

abbrev SpikeDisappears := example_5_1_7_spike

-- 114:41-47 The Cauchy condition quantifies over positive rational tolerances.
def definition_5_1_8 (a : StreamQ) := ∀ e : ℚ, 0 < e → TailSteady e a

abbrev RationalCauchy := definition_5_1_8

-- 114:45-47 Equivalence with Mathlib's strict comparison against a tail anchor.
theorem definition_5_1_8_iff (a : StreamQ) : RationalCauchy a ↔ IsCauSeq abs a := by
  constructor
  · intro h e he
    obtain ⟨N,H⟩ := (h _ (half_pos he)).2
    exact ⟨N,fun j hj => (H j hj N le_rfl).trans_lt (half_lt_self he)⟩
  · intro h e he
    obtain ⟨N,H⟩ := h.cauchy₂ he
    exact ⟨he,N,fun i hi j hj => (H i hi j hj).le⟩

abbrev AnchorCriterion := definition_5_1_8_iff

-- 115:4-14 Replacing positive rational tolerances by real ones makes no change.
theorem remark_5_1_9 (a : StreamQ) :
    RationalCauchy a ↔ ∀ e : ℝ, 0 < e → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      |(a i : ℝ) - a j| ≤ e := by
  constructor
  · intro h e he
    obtain ⟨q,p,l⟩ := exists_rat_btwn he
    obtain ⟨N,H⟩ := (h q (by exact_mod_cast p)).2
    exact ⟨N,fun i hi j hj => le_trans (by exact_mod_cast H i hi j hj) l.le⟩
  · intro h q hq
    obtain ⟨N,H⟩ := h q (by exact_mod_cast hq)
    exact ⟨hq,N,fun i hi j hj => by exact_mod_cast H i hi j hj⟩

abbrev RealCauchyBudgets := remark_5_1_9

-- 115:8-11 The same test is the ordinary metric Cauchy condition on rationals.
theorem remark_5_1_9_metric (a : StreamQ) : RationalCauchy a ↔ CauchySeq a := by
  rw [RealCauchyBudgets, Metric.cauchySeq_iff]
  simp only [Rat.dist_eq]
  constructor
  · intro h e he
    obtain ⟨N,H⟩ := h _ (half_pos he)
    exact ⟨N,fun i hi j hj => (H i hi j hj).trans_lt (half_lt_self he)⟩
  · intro h e he
    obtain ⟨N,H⟩ := h _ he
    exact ⟨N,fun i hi j hj => (H i hi j hj).le⟩

abbrev MetricCauchyCriterion := remark_5_1_9_metric

-- 115:15-23 At offset N the decimal tail has diameter at most one unit in place N+1.
theorem example_5_1_10 (N : ℕ) : Steady (mesh N) (fun i => decimal (N+i)) := by
  have step (i j : ℕ) : decimal (N+i) ≤ decimal (N+j) + mesh N := by
    obtain ⟨hi,lo,_⟩ := DecimalSquareBracket (N+i+1)
    obtain ⟨hj,_,up⟩ := DecimalSquareBracket (N+j+1)
    have b : decimal (N+i) < decimal (N+j) + mesh (N+j) :=
      (sq_lt_sq₀ hi (add_nonneg hj (meshPos _).le)).mp (lo.trans up)
    exact b.le.trans (add_le_add_right (MeshDecreases.antitone (Nat.le_add_right _ _)) _)
  refine ⟨meshPos _, fun i j => abs_le.mpr ?_⟩
  constructor <;> linarith [step i j, step j i]

abbrev DecimalDiameter := example_5_1_10

-- 115:17-23 Budgets one, one tenth and one hundredth work at offsets zero, one and two.
theorem example_5_1_10_tails :
    Steady 1 decimal ∧ Steady 0.1 (fun i => decimal (1+i)) ∧
      Steady 0.01 (fun i => decimal (2+i)) := by
  have h (N : ℕ) (e : ℚ) (he : mesh N ≤ e) : Steady e (fun i => decimal (N+i)) :=
    ⟨(meshPos _).trans_le he, fun i j => ((DecimalDiameter N).2 i j).trans he⟩
  exact ⟨by simpa using h 0 1 (by norm_num [mesh]), h 1 _ (by norm_num [mesh]),
    h 2 _ (by norm_num [mesh])⟩

abbrev ThreeDecimalTails := example_5_1_10_tails

-- 115:23-25 A thousandth fails for the unshifted sequence: its first two terms differ by a hundredth.
theorem example_5_1_10_counterexample : ¬Steady 0.001 decimal := by
  intro h
  have := h.2 0 1
  change |LowerDecimal 1 - LowerDecimal 2| ≤ 0.001 at this
  rw [FirstFiveTruncations.1, FirstFiveTruncations.2.1] at this
  norm_num at this

abbrev DecimalGlobalFailure := example_5_1_10_counterexample

-- 115:23-28 It is eventual steadiness that holds at every positive scale.
theorem example_5_1_10_corrected : RationalCauchy decimal := by
  intro e he
  obtain ⟨N,H⟩ := DecimalApproximantsCauchy e he
  exact ⟨he,N,fun i hi j hj => (H (i+1) (j+1) (by omega) (by omega)).2⟩

abbrev DecimalIsCauchy := example_5_1_10_corrected

-- 115:29-116:6 The sequence beginning at label one with term 1/n is Cauchy.
theorem proposition_5_1_11 : RationalCauchy harmonic := by
  intro e he
  obtain ⟨N,hN⟩ := NaturalAboveRational (1/e)
  have b : harmonic N < e := (one_div_lt (by positivity) he).mpr (by linarith)
  refine ⟨he,N,fun i hi j hj => ?_⟩
  obtain ⟨p,u⟩ := ReciprocalTailBound N i hi
  obtain ⟨q,v⟩ := ReciprocalTailBound N j hj
  exact (width p.le q.le u v).trans b.le

abbrev HarmonicCauchy := proposition_5_1_11

-- 116:17-21 A common nonnegative rational majorant for absolute values, finite or infinite.
def definition_5_1_12_by (ι : Type) (M : ℚ) (a : ι → ℚ) :=
  0 ≤ M ∧ ∀ i, |a i| ≤ M

abbrev BoundedBy := definition_5_1_12_by

-- 116:21-22 Boundedness asks for the existence of such a majorant.
def definition_5_1_12 (ι : Type) (a : ι → ℚ) := ∃ M, BoundedBy ι M a

abbrev HasBound := definition_5_1_12

def signs (n : ℕ) : ℚ := (-1)^n
def signedCount (n : ℕ) := signs n * ((n:ℚ)+1)

-- 116:23-25 The four signed counts have every bound at least four.
theorem example_5_1_13_finite (M : ℚ) (h : 4 ≤ M) :
    BoundedBy (Fin 4) M (fun i => signedCount i.val) := by
  refine ⟨by linarith, fun i => ?_⟩
  fin_cases i <;> norm_num [signedCount, signs] <;> linarith

abbrev FourSignedCounts := example_5_1_13_finite

-- 116:25-26 The infinite signed counts have no bound.
theorem example_5_1_13_infinite : ¬ HasBound ℕ signedCount := by
  rintro ⟨M,_,h⟩
  obtain ⟨n,hn⟩ := NaturalAboveRational M
  have := h n
  rw [signedCount, abs_mul, signs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : 0 < (n:ℚ)+1)] at this
  linarith

abbrev UnboundedSignedCounts := example_5_1_13_infinite

-- 116:26-27 Alternating unit signs are bounded by one but not Cauchy.
theorem example_5_1_13_signs : BoundedBy ℕ 1 signs ∧ ¬RationalCauchy signs := by
  refine ⟨⟨zero_le_one,by simp [signs, abs_pow]⟩, fun h => ?_⟩
  obtain ⟨N,H⟩ := (h 1 zero_lt_one).2
  have b := H N le_rfl (N+1) (by omega)
  rw [show signs N - signs (N+1) = signs N * 2 by unfold signs; rw [pow_succ]; ring,
    abs_mul, signs, abs_pow] at b
  norm_num at b

abbrev BoundedNotCauchy := example_5_1_13_signs

-- 116:28-38 Every finite list of rational terms has a bound, by adjoining the last term.
theorem lemma_5_1_14 (n : ℕ) (a : Fin n → ℚ) : HasBound (Fin n) a := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨M,p,h⟩ := ih (fun i => a i.castSucc)
    refine ⟨M + |a (Fin.last n)|,add_nonneg p (abs_nonneg _),fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_add_of_nonneg_left p
    · exact (h j).trans (le_add_of_nonneg_right (abs_nonneg _))

abbrev FiniteTermsBounded := lemma_5_1_14

-- 116:39-117:5 All prefixes may have bounds without any global bound.
theorem p116_l39 :
    (∀ n, HasBound (Fin n) (fun i => signedCount i.val)) ∧ ¬HasBound ℕ signedCount :=
  ⟨fun n => FiniteTermsBounded n _, UnboundedSignedCounts⟩

abbrev PrefixBoundsNotUniform := p116_l39

theorem prependBound (a : StreamQ) (N : ℕ) (M : ℚ) (p : 0 ≤ M)
    (h : ∀ n ≥ N, |a n| ≤ M) : HasBound ℕ a := by
  obtain ⟨K,hK,H⟩ := FiniteTermsBounded N (fun i => a i.val)
  refine ⟨max K M,hK.trans (le_max_left _ _),fun i => ?_⟩
  rcases lt_or_ge i N with hi|hi
  · exact (H ⟨i,hi⟩).trans (le_max_left _ _)
  · exact (h i hi).trans (le_max_right _ _)

-- 117:11-14 The hint works with any positive budget: combine a finite prefix with a controlled tail.
theorem exercise_5_1_1_hint (a : StreamQ) (e : ℚ) (h : TailSteady e a) : HasBound ℕ a := by
  obtain ⟨he,N,H⟩ := h
  refine prependBound a N (e + |a N|) (by positivity) (fun n hn => ?_)
  calc
    |a n| = |a n - a N + a N| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (H n hn N le_rfl) le_rfl)

abbrev OneSteadyTailSuffices := exercise_5_1_1_hint

-- 117:11-14 Apply the splitting argument at budget one.
theorem exercise_5_1_1 (a : StreamQ) (h : RationalCauchy a) : HasBound ℕ a :=
  OneSteadyTailSuffices a 1 (h 1 zero_lt_one)

abbrev BoundBySplitting := exercise_5_1_1

-- 117:6-9 A Cauchy sequence is bounded.
theorem lemma_5_1_15 (a : StreamQ) : RationalCauchy a → HasBound ℕ a := BoundBySplitting a

abbrev CauchyBound := lemma_5_1_15

end Tao.Analysis1.Chapter05
