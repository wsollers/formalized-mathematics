import Bartle.RealAnalysis.Chapter09.Tests

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real
variable {x y z : SeqR} {s : ℝ}

-- 275:55-57 AlternatingSequence
def definition_9_3_1 (x : SeqR) :=
  (∀ n ≥ 1, 0 < alt x n) ∨ (∀ n ≥ 1, alt x n < 0)
-- 275:59-60 AlternatingMagnitudes
theorem p275_l59 (h : definition_9_3_1 x) : ∃ z : SeqR, (∀ n ≥ 1, 0 < z n) ∧
    ((∀ n ≥ 1, x n = alt z n) ∨ (∀ n ≥ 1, x n = (-1:ℝ)^n*z n)) := by
  rcases h with h|h
  · refine ⟨alt x,h,Or.inl fun n _ => ?_⟩
    simp [alt,← mul_assoc,← pow_add,← two_mul,pow_mul]
  · refine ⟨fun n => -alt x n,fun n hn => neg_pos.mpr (h n hn),Or.inr fun n _ => ?_⟩
    simp [alt,pow_succ,← mul_assoc,← pow_add,← two_mul,pow_mul]

-- 276:41-50 AbelLemma
theorem lemma_9_3_3 (x y : SeqR) (n k : ℕ) :
    ps (fun i => x i*y i) (n+k+1)-ps (fun i => x i*y i) n =
      x (n+k+1)*ps y (n+k+1)-x (n+1)*ps y n +
      ∑ i ∈ range k, (x (n+i+1)-x (n+i+2))*ps y (n+i+1) := by
  induction k with
  | zero => simp only [Nat.add_zero,sum_range_zero,(p101_l26 _).2]; ring
  | succ k ih =>
    rw [sum_range_succ,← Nat.add_assoc,(p101_l26 (fun i => x i*y i)).2 (n+k+1),
      (p101_l26 y).2 (n+k+1)]
    linarith

theorem abelPrefix (x y : SeqR) (n) : ps (fun i => x i*y i) n =
    x (n+1)*ps y n+ps (fun i => (x i-x (i+1))*ps y i) n := by
  induction n with
  | zero => simp [ps,definition_3_7_1]
  | succ n ih =>
    rw [(p101_l26 _).2,ih,(p101_l26 (fun i => (x i-x (i+1))*ps y i)).2,(p101_l26 y).2]
    ring

theorem boundedNull (t : Lim x 0) (b : definition_3_2_1 y) : Lim (fun i => x i*y i) 0 := by
  obtain ⟨M,p,h⟩ := b
  have u := t.abs.mul_const M
  rw [abs_zero,zero_mul] at u
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_ge_atTop 1,u.eventually (gt_mem_nhds e)] with n hn g
  rw [dist_zero_right,norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)).trans_lt g

-- 278:59-60 VariationDirichlet
theorem exercise_9_3_12 (v : Absolute (fun n => x n-x (n+1))) (t : Lim x 0)
    (b : definition_3_2_1 (ps y)) : ordered (fun i => x i*y i) := by
  obtain ⟨s,u⟩ := theorem_9_1_2 (exercise_9_1_7_a v b)
  have g := (boundedNull ((tendsto_add_atTop_iff_nat 1).mpr t) b).add u
  rw [zero_add] at g
  exact ⟨_,g.congr' (.of_forall fun n => (abelPrefix x y n).symm)⟩

theorem decreasingVariation (m : definition_3_3_1_b x) (t : Lim x s) :
    Absolute (fun n => x n-x (n+1)) := by
  refine (p266_l03 (fun n hn => sub_nonneg.mpr (m hn (by change 1 ≤ _; omega) (by omega)))).mpr
    ⟨_,(((tendsto_add_atTop_iff_nat 1).mpr t).const_sub (x 1)).congr' ?_⟩
  exact .of_forall fun n => (telescoping x n).symm

-- 276:56-277:26 DirichletTest
theorem theorem_9_3_4 (m : definition_3_3_1_b x) (t : Lim x 0)
    (b : definition_3_2_1 (ps y)) : ordered (fun i => x i*y i) :=
  exercise_9_3_12 (decreasingVariation m t) t b

-- 277:3-26 DirichletTail
theorem p277_l03 (m : definition_3_3_1_b x) (t : Lim x 0) {B : ℝ}
    (b : ∀ i, |ps y i| ≤ B) (n k : ℕ) :
    |ps (fun i => x i*y i) (n+k+1)-ps (fun i => x i*y i) n| ≤ 2*x (n+1)*B := by
  have p (i : ℕ) : 0 ≤ x (i+1) := le_of_tendsto t
    ((eventually_ge_atTop (i+1)).mono fun j h =>
      m (by change 1 ≤ _; omega) (by change 1 ≤ _; omega) h)
  have A (i j : ℕ) : |x (i+1)*ps y j| ≤ x (i+1)*B := by
    rw [abs_mul,abs_of_nonneg (p i)]; exact mul_le_mul_of_nonneg_left (b _) (p i)
  rw [lemma_9_3_3]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (A _ _) (A _ _))) (abs_sum_le_sum_abs _ _)).trans ?_)
  have L (i : ℕ) : |(x (n+i+1)-x (n+i+2))*ps y (n+i+1)| ≤
      x (n+i+1)*B-x (n+i+2)*B := by
    have e : 0 ≤ x (n+i+1)-x (n+i+2) :=
      sub_nonneg.mpr (m (by change 1 ≤ _; omega) (by change 1 ≤ _; omega) (by omega))
    rw [abs_mul,abs_of_nonneg e,← sub_mul]
    exact mul_le_mul_of_nonneg_left (b _) e
  refine (add_le_add le_rfl (sum_le_sum (fun i _ => L i))).trans ?_
  rw [show (∑ i ∈ range k, (x (n+i+1)*B-x (n+i+2)*B)) =
    x (n+1)*B-x (n+k+1)*B by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; ring]
  exact le_of_eq (by ring)

-- 277:28-37 AbelTest
theorem theorem_9_3_5 (m : definition_3_3_1 x) (t : Lim x s) (h : ordered y) :
    ordered (fun i => x i*y i) := by
  have b : definition_3_2_1 (ps y) := theorem_3_2_2 h.choose_spec
  rcases m with m|m
  · have u := theorem_9_3_4 (x := fun i => s-x i)
      (fun _ hi _ hj l => sub_le_sub_left (m hi hj l) _) (by simpa using t.const_sub s) b
    convert exercise_3_7_4 (scaleSeries s h) (scaleSeries (-1) u) using 1
    all_goals first | rfl | (ext; simp; ring)
  · have u := theorem_9_3_4 (x := fun i => x i-s)
      (fun _ hi _ hj l => by linarith [m hi hj l]) (by simpa using t.sub_const s) b
    convert exercise_3_7_4 (scaleSeries s h) u using 1; ext; simp; ring

-- 278:62-63 OpposingVariations
theorem exercise_9_3_13 (a : definition_3_3_1_b x) (b : definition_3_3_1_a y)
    (c : definition_3_2_1 x) (d : definition_3_2_1 y) :
    Absolute (fun i => (x i+y i)-(x (i+1)+y (i+1))) := by
  obtain ⟨_,t⟩ := (theorem_3_3_2 (.inr a)).mpr c
  obtain ⟨_,u⟩ := (theorem_3_3_2 (.inl b)).mpr d
  have v := decreasingVariation (x := fun i => -y i)
    (fun _ hi _ hj e => neg_le_neg (b hi hj e)) u.neg
  apply absolute_iff.mpr
  convert (absolute_iff.mp (decreasingVariation a t)).sub (absolute_iff.mp v) using 1
  all_goals first | rfl | (ext; simp; ring)

def signs (i : ℕ) := (-1:ℝ)^(i+1)
theorem signBound : definition_3_2_1 (ps signs) := by
  refine ⟨1,one_pos,fun n hn => ?_⟩
  have e : ps signs n = ∑ i ∈ range n, (-1:ℝ)^i := by
    simp [ps,definition_3_7_1,signs,pow_succ]
  rw [e,abs_le]
  have h := geom_sum_mul (-1:ℝ) n
  have g := abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])
  constructor <;> linarith
-- 278:25-25 AlternationByDirichlet
theorem exercise_9_3_4 (m : definition_3_3_1_b z) (t : Lim z 0) : ordered (alt z) := by
  convert theorem_9_3_4 m t signBound using 1; ext; exact mul_comm _ _
-- 275:62-276:23 AlternatingSeriesTest
theorem theorem_9_3_2 (_ : ∀ n ≥ 1, 0 < z n) (m : definition_3_3_1_b z) (t : Lim z 0) :
    ordered (alt z) := exercise_9_3_4 m t

-- 386:63-64 AlternatingBrackets
theorem hint_9_3_2 (m : definition_3_3_1_b z) (h : sumsTo (alt z) s) :
    Monotone (evenSum z) ∧ Antitone (oddSum z) ∧ ∀ n, evenSum z n ≤ s ∧ s ≤ oddSum z n := by
  have a : Antitone (terms z) := fun i j e => m (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
  have e (n) : ps (alt z) n = ∑ i ∈ range n, (-1:ℝ)^i * terms z i := by
    simp [ps,definition_3_7_1,alt,pow_succ,terms]
  have t := h
  rw [sumsTo,p101_l37,funext e] at t
  refine ⟨monotone_nat_of_le_succ fun i => ?_,antitone_nat_of_succ_le fun i => ?_,fun i => ?_⟩
  · have l : z (2*i+2) ≤ z (2*i+1) := a (show 2*i ≤ 2*i+1 by omega)
    linarith [(paritySteps z i).1,(paritySteps z i).2]
  · have l : z (2*(i+1)+1) ≤ z (2*i+2) := a (show 2*i+1 ≤ 2*(i+1) by omega)
    linarith [(paritySteps z i).2,(paritySteps z (i+1)).1]
  · unfold evenSum oddSum; rw [e,e]
    exact ⟨a.alternating_series_le_tendsto t i,a.tendsto_le_alternating_series t i⟩
-- 278:19-21 AlternatingRemainder
theorem exercise_9_3_2_corrected (m : definition_3_3_1_b z) (h : sumsTo (alt z) s) (n : ℕ) :
    |s-ps (alt z) n| ≤ z (n+1) := by
  have b := (hint_9_3_2 m h).2.2
  obtain ⟨i,l⟩ : ∃ i, n=2*i ∨ n=2*i+1 := ⟨n/2,by omega⟩
  rcases l with rfl|rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr (b i).1)]
    linarith [(paritySteps z i).1,(b i).2]
  · rw [abs_of_nonpos (sub_nonpos.mpr (b i).2)]
    linarith [(paritySteps z i).2,(b (i+1)).1]

-- 386:63-64 PlateauObstruction
theorem p386_l63_counterexample :
    ∃ z : SeqR, (∀ n ≥ 1, 0 < z n) ∧ definition_3_3_1_b z ∧ Lim z 0 ∧
      sumsTo (alt z) 0 ∧ (∀ n, evenSum z n = 0) ∧ |0-ps (alt z) 1| = z 2 := by
  let f := fun n : ℕ => (n+1)/2
  let z := fun n => 1/(f n:ℝ)
  have e (n : ℕ) (hn : 1 ≤ n) : 0 < f n := by unfold f; omega
  have p (n : ℕ) (hn : 1 ≤ n) : 0 < z n := by unfold z; have := e n hn; positivity
  have m : definition_3_3_1_b z := fun i hi j _ l =>
    one_div_le_one_div_of_le (by exact_mod_cast e i hi) (by exact_mod_cast
      (show f i ≤ f j by unfold f; omega))
  have t : Lim z 0 := example_3_1_6_a.comp (tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (2*k)).mono fun n l => by unfold f; omega)
  have g (n) : evenSum z n = 0 := by
    induction n with
    | zero => simp [evenSum,ps,definition_3_7_1]
    | succ n ih =>
      rw [(paritySteps z n).2,(paritySteps z n).1,ih]
      simp [z,show f (2*n+2)=f (2*n+1) by unfold f; omega]
  obtain ⟨s,h⟩ := theorem_9_3_2 p m t
  have a := h.comp (show StrictMono (fun i : ℕ => 2*i) by intro i j l; change 2*i < 2*j; omega).tendsto_atTop
  have eq : s = 0 := tendsto_nhds_unique a (tendsto_const_nhds.congr' (.of_forall fun n => (g n).symm))
  exact ⟨z,p,m,t,eq ▸ h,g,by rw [(p101_l26 _).1]; norm_num [alt,z,f]⟩
-- 386:63-64 WeakAlternatingOrder
abbrev p386_l63_corrected := @hint_9_3_2

-- 278:19-21 AlternatingSpike
theorem exercise_9_3_2_counterexample : ∃ w : SeqR, (∀ i ≥ 1, 0 < w i) ∧
    ∃ s, sumsTo (alt w) s ∧ w 2 < |s-ps (alt w) 1| := by
  obtain ⟨v,p,_,_,t,_⟩ := p386_l63_counterexample
  let c := v 1+v 2+1
  let w (i : ℕ) := if i=3 then v i+c else v i
  have e (n : ℕ) (l : 3 ≤ n) : ps (alt w) n = ps (alt v) n+c := by
    induction n,l using Nat.le_induction with
    | base => norm_num [ps,definition_3_7_1,Finset.sum_range_succ,alt,w]; ring
    | succ n hn ih =>
      rw [(p101_l26 _).2,(p101_l26 (alt v)).2,ih]
      simp [alt,w,show n+1≠3 by omega]; ring
  refine ⟨w,fun i hi => by unfold w c; split <;> linarith [p i hi,p 1 le_rfl,p 2 (by decide)],
    0+c,(t.add_const c).congr' ((eventually_ge_atTop 3).mono fun i l => (e i l).symm),?_⟩
  rw [(p101_l26 _).1]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  norm_num [w,alt,c]; linarith

abbrev AlternatingSequence := @definition_9_3_1
abbrev AlternatingMagnitudes := @p275_l59
abbrev AbelLemma := @lemma_9_3_3
abbrev VariationDirichlet := @exercise_9_3_12
abbrev DirichletTest := @theorem_9_3_4
abbrev DirichletTail := @p277_l03
abbrev AbelTest := @theorem_9_3_5
abbrev OpposingVariations := @exercise_9_3_13
abbrev AlternationByDirichlet := @exercise_9_3_4
abbrev AlternatingSeriesTest := @theorem_9_3_2
abbrev AlternatingBrackets := @hint_9_3_2
abbrev AlternatingRemainder := @exercise_9_3_2_corrected
abbrev AlternatingSpike := @exercise_9_3_2_counterexample
abbrev PlateauObstruction := @p386_l63_counterexample
abbrev WeakAlternatingOrder := @p386_l63_corrected

end
end Bartle.RealAnalysis.Chapter09
