import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology

abbrev definition_2_1_1 := ℕ → ℝ
abbrev Sequence := definition_2_1_1
def bounded (x : Sequence) := ∃ B : ℝ, ∀ n, |x n| ≤ B
abbrev idx (n : ℕ) : ℝ := n + 1
abbrev reciprocal : Sequence := fun n => 1 / idx n
abbrev swing : Sequence := fun n => (-1 : ℝ) ^ (n+1)
abbrev odds (n : ℕ) := 2*n
abbrev evens (n : ℕ) := 2*n+1
theorem oddsStrict : StrictMono odds := by intro i j h; unfold odds; omega
theorem evensStrict : StrictMono evens := by intro i j h; unfold evens; omega
theorem idxPos (n : ℕ) : 0 < idx n := by unfold idx; positivity
theorem idxMono : Monotone idx := by intro i j h; unfold idx; gcongr

variable {x y : Sequence} {a b : ℝ}

theorem p051_l14 : bounded x ↔ BddAbove (range x) ∧ BddBelow (range x) := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨⟨B, ?_⟩, ⟨-B, ?_⟩⟩ <;> rintro _ ⟨i,rfl⟩
    · exact (abs_le.mp (h i)).2
    · exact (abs_le.mp (h i)).1
  · rintro ⟨⟨M,h⟩,⟨m,g⟩⟩
    exact ⟨max M (-m), fun i => abs_le.mpr
      ⟨by linarith [le_max_right M (-m), show m ≤ x i from g (mem_range_self i)],
       (h (mem_range_self i)).trans (le_max_left ..)⟩⟩
abbrev BoundsByRange := @p051_l14

theorem p051_l23 : (∀ n, |reciprocal n| ≤ 1) ∧ ¬bounded idx := by
  constructor
  · intro n
    rw [abs_of_pos (one_div_pos.mpr (idxPos n))]
    exact (div_le_iff₀ (idxPos n)).mpr (by unfold idx; simp)
  · rintro ⟨B,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt B
    have := (le_abs_self _).trans (h n)
    unfold idx at this
    linarith
abbrev ReciprocalAndIndexBounds := p051_l23

@[simp] theorem swingOdd (n : ℕ) : swing (odds n) = -1 := by
  simp [swing, odds, pow_succ, pow_mul]
@[simp] theorem swingEven (n : ℕ) : swing (evens n) = 1 := by
  simp [swing, evens, pow_succ, pow_mul]
@[simp] theorem swingAbs (n : ℕ) : |swing n| = 1 := by simp [swing, abs_pow]

theorem p051_l29 (c : ℝ) : range swing = {-1,1} ∧ range (fun _ : ℕ => c) = {c} := by
  refine ⟨Set.ext fun z => ?_, Set.range_const⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨n,rfl⟩
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · left; rw [show n = odds k by unfold odds; omega, swingOdd]
    · right; rw [show n = evens k by unfold evens; omega, swingEven]
  · rintro (rfl|rfl)
    · exact ⟨odds 0, swingOdd 0⟩
    · exact ⟨evens 0, swingEven 0⟩
abbrev RangesIgnoreRepetition := p051_l29

abbrev Lim (x : Sequence) (a : ℝ) := Tendsto x atTop (𝓝 a)
def conv (x : Sequence) := ∃ a, Lim x a

theorem definition_2_1_2 : Lim x a ↔ ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, |x n - a| < ε := by
  simp only [Lim, Metric.tendsto_nhds, eventually_atTop, Real.dist_eq]
abbrev EpsilonDefinition := @definition_2_1_2

theorem p052_l17 (h : Lim x a) {ε : ℝ} (he : 0 < ε) :
    ∃ M, ∀ n ≥ M, x n ∈ Ioo (a-ε) (a+ε) := by
  obtain ⟨M,hM⟩ := definition_2_1_2.mp h ε he
  exact ⟨M, fun n hn => by obtain ⟨l,u⟩ := abs_lt.mp (hM n hn); constructor <;> linarith⟩
abbrev TailInOpenStrip := @p052_l17

theorem example_2_1_3 : Lim (fun _ => 1) 1 := tendsto_const_nhds
abbrev ConstantOneLimit := example_2_1_3
theorem example_2_1_4 : Lim reciprocal 0 := tendsto_one_div_add_atTop_nhds_zero_nat
abbrev ReciprocalLimit := example_2_1_4
theorem p052_l19 : 0 ∉ range reciprocal := by
  rintro ⟨n,h⟩
  exact (one_div_pos.mpr (idxPos n)).ne' h
abbrev UnattainedLimit := p052_l19

theorem example_2_1_5 : ¬conv swing := by
  rintro ⟨a,h⟩
  obtain ⟨M,hM⟩ := definition_2_1_2.mp h (1/2) (by norm_num)
  have ho := hM (odds M) (by unfold odds; omega)
  have he := hM (evens M) (by unfold evens; omega)
  rw [swingOdd,abs_lt] at ho
  rw [swingEven,abs_lt] at he
  linarith
abbrev AlternatingSignsDiverge := example_2_1_5

theorem proposition_2_1_6 (h : Lim x a) (g : Lim x b) : a = b := tendsto_nhds_unique h g
abbrev UniqueLimit := @proposition_2_1_6

theorem p053_l03 : Lim x a ↔ conv x ∧ ∀ b, Lim x b → b = a :=
  ⟨fun h => ⟨⟨a,h⟩,fun _ t => proposition_2_1_6 t h⟩,
    fun ⟨⟨b,t⟩,u⟩ => u b t ▸ t⟩
abbrev SpecifyingTheLimit := @p053_l03

theorem proposition_2_1_7 (h : conv x) : bounded x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨B,hB⟩ := ha.abs.bddAbove_range
  exact ⟨B,fun i => hB (mem_range_self i)⟩
abbrev ConvergenceBoundsSequence := @proposition_2_1_7

theorem p054_l24 : bounded swing ∧ ¬conv swing :=
  ⟨⟨1,fun i => (swingAbs i).le⟩, example_2_1_5⟩
abbrev BoundedDivergentSigns := p054_l24

theorem example_2_1_8 : Lim (fun n => (idx n ^ 2 + 1)/(idx n ^ 2 + idx n)) 1 := by
  have h := (example_2_1_4.pow 2).add_const 1
  have g := example_2_1_4.add_const 1
  have t := h.div g (by norm_num)
  norm_num at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  have := idxPos n
  dsimp [reciprocal]
  field_simp
  ring
abbrev QuadraticQuotientLimit := example_2_1_8

def monoSeq (x : Sequence) := Monotone x ∨ Antitone x
theorem definition_2_1_9 :
    (Monotone x ↔ ∀ i, x i ≤ x (i+1)) ∧ (Antitone x ↔ ∀ i, x (i+1) ≤ x i) :=
  ⟨⟨fun h i => h (Nat.le_succ i), monotone_nat_of_le_succ⟩,
   ⟨fun h i => h (Nat.le_succ i), antitone_nat_of_succ_le⟩⟩
abbrev AdjacentMonotonicity := @definition_2_1_9

theorem p055_l09 : Monotone idx ∧ Antitone reciprocal ∧
    Monotone (fun _ : ℕ => (1 : ℝ)) ∧ Antitone (fun _ : ℕ => (1 : ℝ)) ∧ ¬monoSeq swing := by
  refine ⟨idxMono, fun i j h => one_div_le_one_div_of_le (idxPos i) (idxMono h),
    monotone_const, antitone_const, ?_⟩
  rintro (h|h)
  · have := h (show 1 ≤ (2 : ℕ) by decide); norm_num [swing] at this
  · have := h (show 0 ≤ (1 : ℕ) by decide); norm_num [swing] at this
abbrev MonotoneExamples := p055_l09

theorem theorem_2_1_10 (h : monoSeq x) :
    (bounded x ↔ conv x) ∧ (Monotone x → bounded x → Lim x (⨆ i, x i)) ∧
    (Antitone x → bounded x → Lim x (⨅ i, x i)) := by
  have up (m : Monotone x) (b : bounded x) := tendsto_atTop_ciSup m (p051_l14.mp b).1
  have dn (m : Antitone x) (b : bounded x) := tendsto_atTop_ciInf m (p051_l14.mp b).2
  exact ⟨⟨fun b => h.elim (fun m => ⟨_,up m b⟩) (fun m => ⟨_,dn m b⟩),
    proposition_2_1_7⟩,up,dn⟩
abbrev MonotoneConvergence := @theorem_2_1_10

theorem p056_l08 : (Monotone x → IsLeast (range x) (x 0)) ∧
    (Antitone x → IsGreatest (range x) (x 0)) := by
  constructor <;> intro h <;> refine ⟨mem_range_self _, ?_⟩ <;>
    rintro _ ⟨i,rfl⟩ <;> exact h (Nat.zero_le i)
abbrev FirstTermBounds := @p056_l08

theorem example_2_1_11 :
    let u := fun i => 1 / Real.sqrt (idx i)
    Antitone u ∧ (∀ i, 0 < u i) ∧ (⨅ i, u i) = 0 ∧ Lim u 0 := by
  intro u
  have ha : Antitone u := fun i j h =>
    one_div_le_one_div_of_le (Real.sqrt_pos.2 (idxPos i)) (Real.sqrt_le_sqrt (idxMono h))
  have hp : ∀ i, 0 < u i := fun i => one_div_pos.mpr (Real.sqrt_pos.mpr (idxPos i))
  have ht : Lim u 0 := by simpa [u,reciprocal,Real.sqrt_div] using example_2_1_4.sqrt
  exact ⟨ha,hp,tendsto_nhds_unique (tendsto_atTop_ciInf ha
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (hp i).le⟩) ht,ht⟩
abbrev InverseSquareRoot := example_2_1_11

abbrev harmonicPartial (n : ℕ) := ∑ i ∈ Finset.range (n+1), reciprocal i
theorem example_2_1_12 : StrictMono harmonicPartial ∧
    Antitone (fun i => harmonicPartial (i+1) - harmonicPartial i) ∧
    ¬BddAbove (range harmonicPartial) ∧ ¬conv harmonicPartial := by
  have step (i : ℕ) : harmonicPartial (i+1) = harmonicPartial i + reciprocal (i+1) :=
    Finset.sum_range_succ ..
  have m : StrictMono harmonicPartial := strictMono_nat_of_lt_succ fun i => by
    rw [step]; exact lt_add_of_pos_right _ (one_div_pos.mpr (idxPos _))
  have t : Tendsto harmonicPartial atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  have d : ¬conv harmonicPartial := fun ⟨_,h⟩ => not_tendsto_atTop_of_tendsto_nhds h t
  refine ⟨m, fun i j h => ?_, fun b => d ⟨_,tendsto_atTop_ciSup m.monotone b⟩,d⟩
  dsimp only
  rw [step i,step j,add_sub_cancel_left,add_sub_cancel_left]
  exact p055_l09.2.1 (Nat.succ_le_succ h)
abbrev HarmonicGrowth := example_2_1_12

theorem proposition_2_1_13 {S : Set ℝ} (h : S.Nonempty) (u : BddAbove S) (l : BddBelow S) :
    (∃ f : Sequence, Monotone f ∧ Lim f (sSup S) ∧ ∀ n, f n ∈ S) ∧
    (∃ f : Sequence, Antitone f ∧ Lim f (sInf S) ∧ ∀ n, f n ∈ S) :=
  ⟨exists_seq_tendsto_sSup h u, exists_seq_tendsto_sInf h l⟩
abbrev ApproachBothBounds := @proposition_2_1_13

def definition_2_1_14 (x : Sequence) (k : ℕ) : Sequence := fun i => x (i+k)
abbrev Tail := definition_2_1_14
theorem p057_l14 : Tail x 0 = x ∧ Tail reciprocal 4 = fun n : ℕ => 1 / ((n : ℝ)+5) := by
  refine ⟨rfl,funext fun n => ?_⟩
  simp only [Tail, definition_2_1_14, reciprocal, idx, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  ring
abbrev TailExamples := @p057_l14

theorem proposition_2_1_15 :
    (conv x ↔ ∀ k, conv (Tail x k)) ∧ (conv x ↔ ∃ k, conv (Tail x k)) ∧
    ∀ k a, Lim (Tail x k) a ↔ Lim x a := by
  have h (k : ℕ) : conv (Tail x k) ↔ conv x :=
    exists_congr fun _ => tendsto_add_atTop_iff_nat k
  exact ⟨⟨fun c k => (h k).mpr c, fun c => (h 1).mp (c 1)⟩,
    ⟨fun c => ⟨1,(h 1).mpr c⟩, fun ⟨k,c⟩ => (h k).mp c⟩,
    fun k _ => tendsto_add_atTop_iff_nat k⟩
abbrev TailEquivalences := @proposition_2_1_15

theorem p057_l65 (k : ℕ) (h : ∀ n ≥ k, x n = y n) :
    (conv x ↔ conv y) ∧ ∀ a, Lim x a ↔ Lim y a := by
  have e : Tail x k = Tail y k := funext fun i => h (i+k) (Nat.le_add_left k i)
  have t (a : ℝ) : Lim x a ↔ Lim y a := by
    rw [← proposition_2_1_15.2.2 k, e, proposition_2_1_15.2.2]
  exact ⟨exists_congr t,t⟩
abbrev InitialTermsIrrelevant := @p057_l65

def definition_2_1_16 (x y : Sequence) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ y = x ∘ φ
abbrev Subsequence := definition_2_1_16

theorem p058_l26 (k : ℕ) :
    Subsequence reciprocal (fun n => 1/(3*idx n)) ∧ (y 1 = 0 → ¬Subsequence reciprocal y) ∧
    (y 1 = 1/3 → y 2 = 1/2 → ¬Subsequence reciprocal y) ∧ Subsequence x (Tail x k) := by
  refine ⟨⟨fun i => 3*i+2,by intro i j h; dsimp only; omega,funext fun i => ?_⟩,?_,?_,
    ⟨fun i => i+k, by intro i j h; dsimp only; omega,rfl⟩⟩
  · simp only [reciprocal, idx, Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  · rintro hz ⟨φ,_,rfl⟩; exact p052_l19 ⟨φ 1,hz⟩
  · rintro hu hv ⟨φ,h,rfl⟩
    have := p055_l09.2.1 (h (show 1 < (2 : ℕ) by decide)).le
    simp only [Function.comp_apply] at hu hv
    linarith
abbrev SamplingExamples := @p058_l26

theorem p058_l51 {φ : ℕ → ℕ} (h : StrictMono φ) (i : ℕ) : i ≤ φ i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (h (Nat.lt_succ_self n)))
abbrev IncreasingIndexLowerBound := @p058_l51

theorem proposition_2_1_17 (h : Lim x a) (g : Subsequence x y) : Lim y a := by
  obtain ⟨φ,hφ,rfl⟩ := g
  exact h.comp hφ.tendsto_atTop
abbrev SubsequenceLimit := @proposition_2_1_17

abbrev switches : Sequence := fun i => (swing i+1)/2
theorem example_2_1_18 :
    Lim (switches ∘ evens) 1 ∧ Lim (switches ∘ (fun i => odds (i+1))) 0 ∧ ¬conv switches := by
  have u : Lim (switches ∘ evens) 1 := by
    simpa [switches,Function.comp_def,Lim,show (1+1 : ℝ)/2 = 1 by norm_num] using
      (show Lim (fun _ => 1) 1 from tendsto_const_nhds)
  have v : Lim (switches ∘ (fun i => odds (i+1))) 0 := by
    simpa [switches,Function.comp_def,Lim] using (show Lim (fun _ => 0) 0 from tendsto_const_nhds)
  refine ⟨u,v,?_⟩
  rintro ⟨a,ha⟩
  have e := tendsto_nhds_unique u (ha.comp evensStrict.tendsto_atTop)
  have o := tendsto_nhds_unique v (ha.comp (oddsStrict.tendsto_atTop.comp (tendsto_add_atTop_nat 1)))
  linarith
abbrev TwoConstantSubsequences := example_2_1_18

end Lebl.BasicAnalysis1.Chapter02
