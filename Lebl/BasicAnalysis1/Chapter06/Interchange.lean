import Lebl.BasicAnalysis1.Chapter06.UniformExercises
import Lebl.BasicAnalysis1.Chapter05.Primitives
import Lebl.BasicAnalysis1.Chapter05.Improper
import Mathlib.Topology.UniformSpace.Dini

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter05
open scoped Topology
variable {S : Set ℝ} {a b c : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem recPos (n : ℕ) : 0 < reciprocal n := one_div_pos.mpr (idxPos n)
theorem recUnit (n : ℕ) : reciprocal n ∈ Icc (0:ℝ) 1 :=
  ⟨(recPos n).le,(le_abs_self _).trans (p051_l23.1 n)⟩
theorem recMul (n : ℕ) : idx n * reciprocal n = 1 := by
  unfold reciprocal; field_simp [(idxPos n).ne']

theorem p234_l09 :
    (∀ n, Lim (fun k => idx n/(idx n+idx k)) 0) ∧
    (∀ k, Lim (fun n => idx n/(idx n+idx k)) 1) ∧ (0:ℝ) ≠ 1 := by
  have t (n : ℕ) : Lim (fun k => idx n/(idx n+idx k)) 0 := by
    have s := (tendsto_const_nhds (x := idx n)).div_atTop
      (tendsto_atTop_mono (fun k => le_add_of_nonneg_left (idxPos n).le :
        ∀ k, idx k ≤ idx n+idx k) example_2_3_11.1)
    exact s
  refine ⟨t,fun k => ?_,zero_ne_one⟩
  have w : Lim (fun n => 1-idx k/(idx k+idx n)) 1 := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (t k)
  refine w.congr' (Eventually.of_forall fun n => ?_)
  rw [add_comm (idx k)]
  field_simp [add_pos (idxPos n) (idxPos k)]
  <;> ring
abbrev UnequalIteratedLimits := p234_l09

def ramp (n : ℕ) (x : ℝ) := max (1-idx n*x) 0
def pin (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem pinJump : ¬ContinuousWithinAt pin (Icc 0 1) 0 := by
  intro h
  have t : Lim (fun n => pin (reciprocal n)) (pin 0) :=
    h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨example_2_1_4,Eventually.of_forall recUnit⟩)
  have z : Lim (fun n => pin (reciprocal n)) 0 := by simp [Lim,pin,(idxPos _).ne']
  simpa [pin] using tendsto_nhds_unique t z

theorem example_6_2_1 :
    (∀ n, Continuous (ramp n)) ∧
    (∀ n x, ramp n x = if x < reciprocal n then 1-idx n*x else 0) ∧
    PW ramp pin (Icc 0 1) ∧ ¬ContinuousWithinAt pin (Icc 0 1) 0 := by
  have w (n : ℕ) (x : ℝ) : ramp n x = if x < reciprocal n then 1-idx n*x else 0 := by
    unfold ramp
    simp only [reciprocal,lt_div_iff₀ (idxPos n),mul_comm x]
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  refine ⟨fun n => by unfold ramp; fun_prop,w,fun x hx => ?_,pinJump⟩
  rcases hx.1.eq_or_lt with e|e
  · simp [← e,ramp,pin,Lim]
  apply tendsto_const_nhds.congr'
  filter_upwards [example_2_1_4.eventually (gt_mem_nhds e)] with n hn
  rw [w,if_neg (not_lt.mpr hn.le)]; simp [pin,e.ne']
abbrev ContinuousRampsJump := example_6_2_1

theorem p234_l37 : ∃ x : Sequence, (∀ n, x n ∈ Icc (0:ℝ) 1) ∧ Lim x 0 ∧
    ¬ conv (pin ∘ x) ∧ ∀ n, Lim (ramp n ∘ x) 1 := by
  let x := fun n => if swing n = 1 then (0:ℝ) else reciprocal n
  have k (n) : 0 ≤ x n ∧ x n ≤ reciprocal n := by
    unfold x; split <;> simp [(idxPos n).le]
  have t : Lim x 0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    example_2_1_4 (fun n => (k n).1) (fun n => (k n).2)
  refine ⟨x,fun n => ⟨(k n).1,(k n).2.trans (recUnit n).2⟩,t,?_,fun n => ?_⟩
  · rintro ⟨a,h⟩
    obtain ⟨N,w⟩ := definition_2_1_2.mp h (1/2) (by norm_num)
    have u := w (odds N) (by unfold odds; omega)
    have v := w (evens N) (by unfold evens; omega)
    norm_num [Function.comp_def,x,pin,(idxPos _).ne',abs_lt] at u v
    linarith
  · simpa [show ramp n 0 = 1 by simp [ramp]] using
      ((example_6_2_1.1 n).continuousAt (x := 0)).tendsto.comp t
abbrev MissingOuterSequenceLimit := p234_l37

theorem theorem_6_2_2 (h : ∀ n, ContinuousOn (F n) S) (t : UC F f S) :
    ContinuousOn f S := t.continuousOn (Eventually.of_forall h).frequently
abbrev UniformLimitContinuous := @theorem_6_2_2
theorem p235_l06 (h : ∀ n, ContinuousOn (F n) S) (t : UC F f S)
    {x : ℕ → ℝ} (u : ∀ k, x k ∈ S) (v : Lim x c) (hc : c ∈ S) :
    (∀ k, Lim (fun n => F n (x k)) (f (x k))) ∧ (∀ n, Lim (fun k => F n (x k)) (F n c)) ∧
    Lim (fun k => f (x k)) (f c) ∧ Lim (fun n => F n c) (f c) := by
  have w : Tendsto x atTop (𝓝[S] c) := tendsto_nhdsWithin_iff.mpr ⟨v,Eventually.of_forall u⟩
  exact ⟨fun k => t.tendsto_at (u k),fun n => (h n c hc).tendsto.comp w,
    (theorem_6_2_2 h t c hc).tendsto.comp w,t.tendsto_at hc⟩
abbrev ContinuousIteratedLimits := @p235_l06

theorem boundRI (h : RI f a b) : Bound (Icc a b) f := by
  obtain ⟨M,_,t⟩ := absoluteBound h.2.1
  exact ⟨M,t⟩

theorem p237_l39 (h : ∀ n, RI (F n) a b) (t : UC F f (Icc a b)) : Bd f a b := by
  obtain ⟨M,k⟩ := limitBound (fun n => boundRI (h n)) t
  exact ⟨-M,M,fun x hx => abs_le.mp (k x hx)⟩
abbrev BoundedRiemannLimit := @p237_l39

theorem theorem_6_2_4 (h : ∀ n, RI (F n) a b) (t : UC F f (Icc a b)) :
    RI f a b ∧ Lim (fun n => area (F n) a b) (area f a b) := by
  have e := (h 0).1
  have z := p237_l39 h t
  have i : RI f a b := by
    refine ⟨e,z,le_antisymm (z.order e) (le_of_forall_pos_le_add fun ε he => ?_)⟩
    obtain ⟨d,p,k⟩ := smallProduct (2*(b-a)) he
    obtain ⟨n,w⟩ := p229_l35.mp t d p
    have q := example_5_1_11 e d
    have l := (h n).sub q.1
    have r := exercise_5_2_2 (h n) q.1
    have u := (proposition_5_2_6 e l.1.2.1 z (fun x hx => by
      linarith [(abs_lt.mp (w n le_rfl x hx)).2])).1
    have v := (proposition_5_2_6 e z r.1.2.1 (fun x hx => by
      linarith [(abs_lt.mp (w n le_rfl x hx)).1])).2.1
    rw [← (p185_l36 l.1).1,l.2,q.2] at u
    rw [← (p185_l36 r.1).2,r.2,q.2] at v
    linarith
  refine ⟨i,definition_2_1_2.mpr fun ε he => ?_⟩
  obtain ⟨d,p,k⟩ := smallProduct (b-a) he
  obtain ⟨N,w⟩ := p229_l35.mp t d p
  refine ⟨N,fun n hn => ?_⟩
  have q := (h n).sub i
  rw [← q.2]
  exact (p185_l74 q.1 fun x hx => (w n hn x hx).le).trans_lt ((mul_comm ..).trans_lt k)
abbrev UniformRiemannInterchange := @theorem_6_2_4

theorem example_6_2_5 : Lim (fun n => area (ripple n) 0 1) (1/2) := by
  have k := (theorem_6_2_4 (fun n => lemma_5_2_7 zero_le_one
    (by unfold ripple; fun_prop)) example_6_1_11.1).2
  have e := everywhere (F := fun t => t^2/2) continuous_id
    (fun t => by convert! ((hasDerivAt_id' t).fun_pow 2).div_const 2 using 1 <;> norm_num <;> ring) 0 1
  norm_num at e
  rwa [e] at k
abbrev RippleIntegral := example_6_2_5

theorem exercise_6_2_3 (h : RI f 0 1) :
    (∀ n, RI (fun x => f x / idx n) 0 1) ∧ Lim (fun n => area (fun x => f x/idx n) 0 1) 0 := by
  have k (n) : Has (fun x => f x/idx n) 0 1 (reciprocal n * area f 0 1) := by
    simpa [reciprocal,div_eq_mul_inv,mul_comm] using h.scale (reciprocal n)
  refine ⟨fun n => (k n).1,?_⟩
  have w : Lim (fun n => reciprocal n * area f 0 1) 0 := by
    simpa using example_2_1_4.mul_const (area f 0 1)
  exact w.congr' (Eventually.of_forall fun n => (k n).2.symm)
abbrev ScaleIntegralsToZero := @exercise_6_2_3

theorem zeroAreas (h : ∀ n, RI (F n) a b) (t : UC F (fun _ => 0) (Icc a b)) :
    Lim (fun n => area (F n) a b) 0 := by
  have w := (theorem_6_2_4 h t).2
  rwa [(example_5_1_11 (h 0).1 0).2,zero_mul] at w

theorem exercise_6_2_4 :
    Lim (fun n => area (fun x => Real.exp (-idx n*x^2)) 1 2) 0 := by
  apply zeroAreas (fun _ => lemma_5_2_7 (by norm_num) (by fun_prop))
  refine uniformMajorant (Real.tendsto_exp_atBot.comp example_2_3_11.2.2)
    fun n x hx => ?_
  rw [sub_zero,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  change -idx n*x^2 ≤ -idx n
  nlinarith [mul_nonneg (idxPos n).le (show 0 ≤ x^2-1 by nlinarith [hx.1])]
abbrev GaussianAwayFromOrigin := exercise_6_2_4

def p243_l49 (f : ℝ → ℝ) := area (fun x => |f x|) 0 1
abbrev RiemannL1Norm := p243_l49
abbrev p243_l60 := @exercise_5_2_15
abbrev AbsoluteRiemannEstimate := @p243_l60
def p243_l62 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :=
  Lim (fun n => p243_l49 (fun x => F n x-f x)) 0
abbrev MeanAbsoluteConvergence := p243_l62
theorem exercise_6_2_8 (h : ∀ n, RI (F n) 0 1) (t : UC F (fun _ => 0) (Icc 0 1)) :
    Lim (fun n => p243_l49 (F n)) 0 := by
  refine zeroAreas (fun n => (p243_l60 (h n)).1) (p229_l35.mpr ?_)
  simpa using p229_l35.mp t
abbrev UniformGivesMeanDecay := @exercise_6_2_8

theorem exercise_6_2_10 (h : ∀ n, ContinuousOn (F n) (Icc a b))
    (m : ∀ x ∈ Icc a b, ∀ n, 0 ≤ F (n+1) x ∧ F (n+1) x ≤ F n x)
    (t : PW F (fun _ => 0) (Icc a b)) : UC F (fun _ => 0) (Icc a b) :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc h
    (fun x hx => antitone_nat_of_succ_le fun n => (m x hx n).2) continuousOn_const t
abbrev DiniOnInterval := @exercise_6_2_10

theorem exercise_6_2_11 (h : ∀ n, ContinuousOn (F n) (Icc a b)) (k : ContinuousOn f (Icc a b))
    (t : PW F f (Icc a b)) (m : ∀ x ∈ Icc a b, Monotone (fun n => |F n x-f x|) ∨
      Antitone (fun n => |F n x-f x|)) : UC F f (Icc a b) := by
  let E := fun n x => |F n x-f x|
  have z : PW E (fun _ => 0) (Icc a b) := fun x hx => by
    simpa [E] using ((t x hx).sub_const (f x)).abs
  refine exercise_6_1_7 (exercise_6_2_10 (fun n => ((h n).sub k).abs) ?_ z)
    (fun _ _ _ => le_rfl)
  intro x hx n
  refine ⟨abs_nonneg _,?_⟩
  rcases m x hx with i|i
  · exact (le_of_tendsto_of_tendsto tendsto_const_nhds (z x hx)
      ((eventually_ge_atTop (n+1)).mono fun _ p => i p)).trans (abs_nonneg _)
  · exact i (Nat.le_succ n)
abbrev DiniForMonotoneErrors := @exercise_6_2_11

end Lebl.BasicAnalysis1.Chapter06
