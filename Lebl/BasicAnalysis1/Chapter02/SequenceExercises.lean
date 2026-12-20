import Lebl.BasicAnalysis1.Chapter02.Sequences
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y : Sequence} {a b : ℝ}

theorem exercise_2_1_1 : ¬bounded (fun i => 3 * idx i) := by
  rintro ⟨B,h⟩
  obtain ⟨i,hi⟩ := exists_nat_gt B
  have := (le_abs_self _).trans (h i)
  unfold idx at this; linarith [Nat.cast_nonneg (α := ℝ) i]
abbrev TripleIndexUnbounded := exercise_2_1_1

theorem exercise_2_1_2 : ¬conv idx := fun h => p051_l23.2 (proposition_2_1_7 h)
abbrev IndexDiverges := exercise_2_1_2

theorem exercise_2_1_7_a : Lim x 0 ↔ Lim (fun i => |x i|) 0 := by
  simp only [definition_2_1_2, sub_zero, abs_abs]
abbrev NullIffAbsoluteNull := @exercise_2_1_7_a

theorem exercise_2_1_3 : Lim (fun i => swing i / (2*idx i)) 0 := by
  apply exercise_2_1_7_a.mpr
  have h : Lim (fun i => reciprocal i / 2) 0 := by simpa using example_2_1_4.div_const 2
  exact h.congr' (Eventually.of_forall fun i => by
    dsimp only
    rw [abs_div,swingAbs,abs_of_pos (mul_pos (by norm_num) (idxPos i))]
    unfold reciprocal; rw [div_div, mul_comm])
abbrev DampedSigns := exercise_2_1_3

theorem exercise_2_1_4 : Lim (fun i => ((2:ℝ) ^ (i+1))⁻¹) 0 := by
  simpa [inv_pow, Lim, Function.comp_def] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
abbrev InversePowersOfTwo := exercise_2_1_4

theorem exercise_2_1_5 : Lim (fun i => idx i / (idx i+1)) 1 := by
  have h : Lim (fun i => 1 - reciprocal (i+1)) 1 := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (example_2_1_4.comp (tendsto_add_atTop_nat 1))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [reciprocal,idx,Nat.cast_add,Nat.cast_one]
  field_simp; ring
abbrev IndexOverSuccessor := exercise_2_1_5

theorem exercise_2_1_6 : Lim (fun i => idx i / (idx i ^ 2+1)) 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds example_2_1_4
  · intro i; exact div_nonneg (idxPos i).le (by positivity)
  · intro i; apply (div_le_div_iff₀ (by positivity) (idxPos i)).mpr; nlinarith
abbrev IndexOverQuadratic := exercise_2_1_6

theorem exercise_2_1_7_b : ∃ x : Sequence, conv (fun n => |x n|) ∧ ¬conv x :=
  ⟨swing,⟨1,by simpa only [swingAbs] using example_2_1_3⟩,example_2_1_5⟩
abbrev AbsoluteLimitInsufficient := exercise_2_1_7_b

theorem exercise_2_1_8 : Lim (fun i => 2^(i+1) / (Nat.factorial (i+1) : ℝ)) 0 :=
  (FloorSemiring.tendsto_pow_div_factorial_atTop (2:ℝ)).comp (tendsto_add_atTop_nat 1)
abbrev FactorialDominatesTwo := exercise_2_1_8

theorem idxTop : Tendsto idx atTop atTop :=
  tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem byInf (m : Antitone x) (l : ∀ i, a ≤ x i) (w : ∀ y > a, ∃ i, x i < y) :
    Antitone x ∧ bounded x ∧ Lim x a := by
  have d : BddBelow (range x) := ⟨a,by rintro _ ⟨i,rfl⟩; exact l i⟩
  have b := p051_l14.mpr ⟨⟨x 0,(p056_l08.2 m).2⟩,d⟩
  have t := (theorem_2_1_10 (.inr m)).2.2 m b
  have e : (⨅ i, x i) = a := by
    apply le_antisymm _ (le_ciInf l)
    by_contra! g
    obtain ⟨i,u⟩ := w _ g
    exact u.not_ge (ciInf_le d i)
  exact ⟨m,b,e ▸ t⟩

theorem exercise_2_1_9 :
    let u := fun i => 1 / idx i ^ (1/3:ℝ)
    Antitone u ∧ bounded u ∧ Lim u 0 := by
  intro u
  have p (i) := Real.rpow_pos_of_pos (idxPos i) (1/3:ℝ)
  refine byInf (fun i j h => one_div_le_one_div_of_le (p i)
    (Real.rpow_le_rpow (idxPos i).le (idxMono h) (by norm_num)))
    (fun i => (one_div_pos.mpr (p i)).le) ?_
  intro y hy
  obtain ⟨i,t⟩ := (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp idxTop).eventually
    (eventually_gt_atTop (1/y))).exists
  exact ⟨i,(div_lt_iff₀ (p i)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hy).mp t)⟩
abbrev MonotoneInverseCubeRoot := exercise_2_1_9

theorem exercise_2_1_10 :
    let u := fun i => (idx i+1)/idx i
    Antitone u ∧ bounded u ∧ Lim u 1 := by
  have e : (fun i => (idx i+1)/idx i) = fun i => reciprocal i + 1 := by
    ext i; rw [add_div,div_self (idxPos i).ne',add_comm]
  rw [e]
  refine byInf (fun _ _ h => add_le_add (p055_l09.2.1 h) le_rfl)
    (fun i => le_add_of_nonneg_left (one_div_pos.mpr (idxPos i)).le) ?_
  intro y hy
  obtain ⟨i,t⟩ := (example_2_1_4.eventually (gt_mem_nhds (sub_pos.mpr hy))).exists
  exact ⟨i,lt_sub_iff_add_lt.mp t⟩
abbrev MonotoneSuccessorQuotient := exercise_2_1_10

theorem exercise_2_1_11 (m : Antitone x) : (bounded x ↔ conv x) ∧
    (bounded x → Lim x (⨅ i, x i)) :=
  ⟨(theorem_2_1_10 (.inr m)).1,(theorem_2_1_10 (.inr m)).2.2 m⟩
abbrev DecreasingConvergence := @exercise_2_1_11
abbrev exercise_2_1_12 := @proposition_2_1_13
abbrev MonotoneBoundApproximants := @exercise_2_1_12

theorem exercise_2_1_13 (m : monoSeq x) (k : ℕ) (h : Lim x (x k)) :
    ∀ n ≥ k, x n = x k := by
  intro n hn
  rcases m with m|m
  · exact le_antisymm (ge_of_tendsto h ((eventually_ge_atTop n).mono fun _ => @m n _)) (m hn)
  · exact le_antisymm (m hn) (le_of_tendsto h ((eventually_ge_atTop n).mono fun _ => @m n _))
abbrev MonotoneFreezesAtLimit := @exercise_2_1_13

theorem exercise_2_1_14 : StrictMono evens ∧ Lim (swing ∘ evens) 1 :=
  ⟨evensStrict, by simpa only [Function.comp_def,swingEven] using example_2_1_3⟩
abbrev EvenSigns := exercise_2_1_14

abbrev mixed : Sequence := fun i => if i % 2 = 0 then idx i else reciprocal i
theorem exercise_2_1_15_a : ¬bounded mixed := by
  rintro ⟨B,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hb := (le_abs_self _).trans (h (2*n))
  simp [mixed,idx] at hb
  linarith [Nat.cast_nonneg (α := ℝ) n]
abbrev MixedUnbounded := exercise_2_1_15_a
theorem exercise_2_1_15_b : StrictMono evens ∧ Lim (mixed ∘ evens) 0 :=
  ⟨evensStrict, (example_2_1_4.comp evensStrict.tendsto_atTop).congr'
    (Eventually.of_forall fun i => by simp [mixed,evens])⟩
abbrev MixedEvenLimit := exercise_2_1_15_b

theorem exercise_2_1_16 {φ ψ : ℕ → ℕ} (f : StrictMono φ) (g : StrictMono ψ)
    (u : Lim (x ∘ φ) a) (v : Lim (x ∘ ψ) b) (hne : a ≠ b) : ¬conv x := by
  rintro ⟨c,h⟩
  have aux {θ : ℕ → ℕ} (m : StrictMono θ) : Lim (x ∘ θ) c := by
    apply definition_2_1_2.mpr
    intro ε he
    obtain ⟨M,hM⟩ := definition_2_1_2.mp h ε he
    exact ⟨M, fun n hn => hM _ (hn.trans (p058_l51 m n))⟩
  exact hne ((tendsto_nhds_unique u (aux f)).trans (tendsto_nhds_unique (aux g) v))
abbrev DistinctSublimitsPrecludeLimit := @exercise_2_1_16

theorem exercise_2_1_17 : ∃ x : Sequence, ∀ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (x ∘ φ) a := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  refine ⟨fun i => q (Nat.unpair i).2,fun a => ?_⟩
  obtain ⟨r,_,_,hr⟩ := Real.exists_seq_rat_strictMono_tendsto a
  choose k hk using fun i => hq (r i)
  obtain ⟨φ,m,h⟩ := strictMono_subseq_of_id_le (fun i => Nat.left_le_pair i (k i))
  exact ⟨_,h,(hr.comp m.tendsto_atTop).congr' (Eventually.of_forall fun i => by simp [hk])⟩
abbrev UniversalSequence := exercise_2_1_17

theorem exercise_2_1_18 (h : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, |x n - a| ≤ ε) : Lim x a := by
  apply definition_2_1_2.mpr
  intro ε he
  obtain ⟨M,hM⟩ := h (ε/2) (half_pos he)
  exact ⟨M, fun n hn => (hM n hn).trans_lt (half_lt_self he)⟩
abbrev WeakEpsilonEstimate := @exercise_2_1_18

theorem exercise_2_1_19 (k : ℕ) (h : ∀ n ≥ k, x n = a) : Lim x a :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => (h n hn).symm⟩)
abbrev EventuallyConstant := @exercise_2_1_19

abbrev peak : Sequence := fun i => idx i/(idx i^2+16)
theorem exercise_2_1_21 : StrictAnti (Tail peak 3) := by
  intro i j h
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hi : 4 ≤ idx (i+3) := by simp [idx]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hj : idx (i+3) < idx (j+3) := by unfold idx; gcongr
  have hp : 16 < idx (i+3)*idx (j+3) := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hj) (sub_pos.mpr hp)]
abbrev TailAfterPeak := exercise_2_1_21

theorem p058_l03 : StrictMonoOn peak (Iic 3) ∧ (∀ n, 0 < peak n) ∧ conv peak := by
  have p (n) : 0 < peak n := div_pos (idxPos n) (by positivity)
  refine ⟨?_,p,proposition_2_1_15.2.1.mpr ⟨3,_,tendsto_atTop_ciInf
    exercise_2_1_21.antitone ⟨0,by rintro _ ⟨i,rfl⟩; exact (p _).le⟩⟩⟩
  intro i _ j hj h
  have : j ≤ 3 := hj
  interval_cases j <;> interval_cases i <;> norm_num [peak,idx]
abbrev InitialRiseAndConvergence := p058_l03

theorem joinParity (u : Lim (x ∘ odds) a) (v : Lim (x ∘ evens) a) : Lim x a := by
  apply definition_2_1_2.mpr
  intro ε he
  obtain ⟨M,hM⟩ := definition_2_1_2.mp u ε he
  obtain ⟨N,hN⟩ := definition_2_1_2.mp v ε he
  refine ⟨2*(M+N),fun n hn => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simpa only [Function.comp_apply,show odds (n/2) = n by unfold odds; omega] using
      hM (n/2) (by omega)
  · simpa only [Function.comp_apply,show evens (n/2) = n by unfold evens; omega] using
      hN (n/2) (by omega)

theorem exercise_2_1_20 (h : ∀ i, y (evens i) = x ((i+1)^2-1) ∧ y (odds i) = x i) :
    (conv x ↔ conv y) ∧ ∀ a, Lim x a ↔ Lim y a := by
  have t : Tendsto (fun i : ℕ => (i+1)^2-1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    change i ≤ (i+1)^2-1
    have : i+1 ≤ (i+1)^2 := by nlinarith
    omega
  have f (a : ℝ) : Lim x a ↔ Lim y a := by
    constructor
    · intro g
      exact joinParity (g.congr' (Eventually.of_forall fun i => (h i).2.symm))
        ((g.comp t).congr' (Eventually.of_forall fun i => (h i).1.symm))
    · intro g
      exact (g.comp oddsStrict.tendsto_atTop).congr' (Eventually.of_forall fun i => (h i).2)
  exact ⟨exists_congr f,f⟩
abbrev InterleaveSquareIndices := @exercise_2_1_20

abbrev thirds (i : ℕ) := 3*i+2
theorem exercise_2_1_22 (u : conv (x ∘ odds)) (v : conv (x ∘ evens)) (w : conv (x ∘ thirds)) :
    conv x := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  obtain ⟨c,hc⟩ := w
  have e : a = c := tendsto_nhds_unique
    (ha.comp (show StrictMono (fun i : ℕ => 3*i+1) by intro i j h; dsimp only; omega).tendsto_atTop)
    (by simpa only [Function.comp_def, odds, thirds, show ∀ i : ℕ, 3*(2*i)+2 = 2*(3*i+1)
      from fun i => by omega] using hc.comp oddsStrict.tendsto_atTop)
  have f : b = c := tendsto_nhds_unique
    (hb.comp (show StrictMono thirds by intro i j h; unfold thirds; omega).tendsto_atTop)
    (by simpa only [Function.comp_def, evens, thirds, show ∀ i : ℕ, 3*(2*i+1)+2 = 2*(3*i+2)+1
      from fun i => by omega] using hc.comp evensStrict.tendsto_atTop)
  subst a; subst b; exact ⟨c,joinParity ha hb⟩
abbrev TwoAndThreeSampling := @exercise_2_1_22

theorem exercise_2_1_23 (h : monoSeq x) {φ : ℕ → ℕ} (m : StrictMono φ) :
    Lim x a ↔ Lim (x ∘ φ) a :=
  h.elim (fun u => tendsto_iff_tendsto_subseq_of_monotone u m.tendsto_atTop)
    (fun u => tendsto_iff_tendsto_subseq_of_antitone u m.tendsto_atTop)
abbrev OneMonotoneSubsequenceSuffices := @exercise_2_1_23

end Lebl.BasicAnalysis1.Chapter02
