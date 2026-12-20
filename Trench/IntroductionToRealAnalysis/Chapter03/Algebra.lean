import Trench.IntroductionToRealAnalysis.Chapter03.Criteria
import Trench.IntroductionToRealAnalysis.Chapter03.Samples
import Lebl.BasicAnalysis1.Chapter05.Oscillation
import Lebl.BasicAnalysis1.Chapter05.Improper
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Real
variable {a b c d x y M : ℝ} {f g : ℝ → ℝ}

theorem exercise_3_2_5 (h : RI f a b) (k : Bd g a b) (S : Set ℝ)
    (w : EqOn f g (Icc a b \ S))
    (C : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (l r : ℕ → ℝ),
      (∀ i < n, a ≤ l i ∧ l i ≤ r i ∧ r i ≤ b) ∧
      (∀ t ∈ S, ∃ i < n, t ∈ Icc (l i) (r i)) ∧
      ∑ i ∈ Finset.range n, (r i-l i) < ε) : Has g a b (area f a b) := by
  classical
  obtain ⟨K,i,B⟩ := absoluteBound h.2.1
  obtain ⟨L,j,D⟩ := absoluteBound k
  have z : ∀ ε : ℝ, 0 < ε → area f a b-ε < lower g a b ∧ upper g a b < area f a b+ε := by
    intro ε t
    obtain ⟨n,l,r,A,E,F⟩ := C _ (div_pos t (add_pos i j))
    let U := fun x => ∑ u ∈ Finset.range n, (K+L)*ElementaryStep (Icc (l u) (r u)) x
    have W := exercise_5_2_13 h.1 n (fun u => Icc (l u) (r u)) l r (fun _ => K+L)
      (fun u hu => ⟨(A u hu).2.1,Ioo_subset_Icc_self,Subset.rfl⟩)
    have R : RI U a b := W.1
    have p : area U a b < ε := by
      apply lt_of_eq_of_lt W.2
      rw [← Finset.mul_sum]
      have H : ∑ u ∈ Finset.range n, overlap a b (l u) (r u) =
          ∑ u ∈ Finset.range n, (r u-l u) := by
        apply Finset.sum_congr rfl; intro u hu
        obtain ⟨o,q,s⟩ := A u (Finset.mem_range.mp hu)
        simp [overlap,min_eq_right s,max_eq_right o,max_eq_right (sub_nonneg.mpr q)]
      rw [H,mul_comm]; exact (lt_div_iff₀ (add_pos i j)).mp F
    have q (x : ℝ) (hx : x ∈ Icc a b) : |g x-f x| ≤ U x := by
      have P (u : ℕ) (_ : u ∈ Finset.range n) :
          0 ≤ (K+L)*ElementaryStep (Icc (l u) (r u)) x := by
        unfold ElementaryStep p198_l81; rw [indicator_apply]; split <;> positivity
      by_cases t : x ∈ S
      · obtain ⟨u,hu,m⟩ := E x t
        apply le_trans _ (Finset.single_le_sum P (Finset.mem_range.mpr hu))
        rw [ElementaryStep,p198_l81,indicator_of_mem m,mul_one]
        linarith [abs_sub (g x) (f x),B x hx,D x hx]
      rw [w ⟨hx,t⟩,sub_self,abs_zero]; exact Finset.sum_nonneg P
    have l' := h.sub R
    have u' := exercise_5_2_2 h R
    have L' := (proposition_5_2_6 h.1 l'.1.2.1 k
      (fun x hx => by linarith [(abs_le.mp (q x hx)).1])).1
    have U' := (proposition_5_2_6 h.1 k u'.1.2.1
      (fun x hx => by linarith [(abs_le.mp (q x hx)).2])).2.1
    rw [← (p185_l36 l'.1).1,l'.2] at L'
    rw [← (p185_l36 u'.1).2,u'.2] at U'
    constructor <;> linarith
  have l : area f a b ≤ lower g a b := by
    by_contra! p; linarith [(z _ (sub_pos.mpr p)).1]
  have u : upper g a b ≤ area f a b := by
    by_contra! p; linarith [(z _ (sub_pos.mpr p)).2]
  have m := k.order h.1
  exact ⟨⟨h.1,k,by linarith⟩,(area_of_le h.1).trans (by linarith)⟩
abbrev FiniteShortCoversMakeChangesInvisible := @exercise_3_2_5 -- 144:34-45

abbrev theorem_3_3_1 := @exercise_5_2_2
abbrev IntegrateSum := @theorem_3_3_1 -- 145:55-146:70
abbrev theorem_3_3_2 := @RI.scale
abbrev IntegrateScalarMultiple := @theorem_3_3_2 -- 146:72-79
abbrev exercise_3_3_1 := @theorem_3_3_2
abbrev ScalarLawViaSampleScaling := @exercise_3_3_1 -- 159:77-78

theorem theorem_3_3_3 (e : a ≤ b) (n : ℕ) (w : ℕ → ℝ) (u : ℕ → ℝ → ℝ)
    (h : ∀ i < n, RI (u i) a b) :
    Has (fun t => ∑ i ∈ Finset.range n, w i*u i t) a b
      (∑ i ∈ Finset.range n, w i*area (u i) a b) := by
  induction n with
  | zero => simpa using example_5_1_11 e 0
  | succ n ih =>
    have i := ih fun j k => h j (Nat.lt_succ_of_lt k)
    have j := (h n (Nat.lt_succ_self _)).scale (w n)
    have r := theorem_3_3_1 i.1 j.1
    rw [i.2,j.2] at r
    simpa only [Finset.sum_range_succ] using r
abbrev IntegrateFiniteLinearCombination := @theorem_3_3_3 -- 146:81-95
abbrev exercise_3_3_2 := @theorem_3_3_3
abbrev FiniteLinearityByInduction := @exercise_3_3_2 -- 159:79-80
abbrev theorem_3_3_4 := @RI.mono
abbrev IntegralRespectsOrder := @theorem_3_3_4 -- 147:3-33
abbrev theorem_3_3_5 := @exercise_5_2_15
abbrev IntegralModulusInequality := @theorem_3_3_5 -- 147:34-148:16
abbrev theorem_3_3_6 := @RI.mul
abbrev ProductIsIntegrable := @theorem_3_3_6 -- 148:17-63

theorem exercise_3_3_3 : ∃ f, ¬ RI f 0 1 ∧ RI (fun x => |f x|) 0 1 := by
  let f := fun x => 2*dirichlet x-1
  refine ⟨f,fun h => example_5_1_4.2.2.2 ?_,?_⟩
  · have w := ((exercise_5_2_2 h (example_5_1_11 zero_le_one 1).1).1.scale (1/2)).1
    exact (p188_l43 w fun _ _ => by unfold f; ring).1
  exact (p188_l43 (example_5_1_11 zero_le_one 1).1 fun x _ => by
    unfold f dirichlet; split <;> norm_num).1
abbrev SignOscillationHiddenByAbsoluteValue := exercise_3_3_3 -- 159:81-82

theorem p159_l84 (i : RI f a b) (j : RI g a b)
    (u : ∀ t ∈ Icc a b, x ≤ f t) (v : ∀ t ∈ Icc a b, y ≤ g t) :
    (∀ t ∈ Icc a b, 0 ≤ f t-x ∧ 0 ≤ g t-y) ∧
      RI (fun t => (f t-x)*(g t-y)) a b := by
  have F := (i.sub (example_5_1_11 i.1 x).1).1
  have G := (j.sub (example_5_1_11 j.1 y).1).1
  refine ⟨fun t h => ⟨sub_nonneg.mpr (u t h),sub_nonneg.mpr (v t h)⟩,?_⟩
  have P := (((theorem_3_3_1 F G).1.sq.sub F.sq).1.sub G.sq).1.scale (1/2)
  exact (p188_l43 P.1 (g := fun t => (f t-x)*(g t-y)) fun _ _ => by ring).1
abbrev ProductsOfLowerBoundShifts := @p159_l84 -- 159:84-86

theorem exercise_3_3_4 (i : RI f a b) (j : RI g a b) : RI (fun t => f t*g t) a b := by
  obtain ⟨m,_,u⟩ := i.2.1; obtain ⟨n,_,v⟩ := j.2.1
  have k := (p159_l84 (x := m) (y := n) i j (fun x hx => (u x hx).1)
    (fun x hx => (v x hx).1)).2
  have l := theorem_3_3_1 (theorem_3_3_1 k (i.scale n).1).1 (j.scale m).1
  exact (p188_l43 (l.1.sub (example_5_1_11 i.1 (m*n)).1).1 fun _ _ => by ring).1
abbrev ReduceProductsToNonnegativeFactors := @exercise_3_3_4 -- 159:83-86

theorem exercise_3_3_5 (h : RI f a b) (i : 0 < c) (k : ∀ t ∈ Icc a b, c ≤ |f t|) :
    RI (fun t => 1/f t) a b := by
  let g := fun t => 1/f t
  have B : Bd g a b := by
    refine ⟨-(1/c),1/c,fun t ht => abs_le.mp ?_⟩
    unfold g; rw [abs_div,abs_one]; exact one_div_le_one_div_of_le i (k t ht)
  apply integrableOfSmallGaps B
  intro ε t
  obtain ⟨p,w⟩ := (proposition_5_1_13 h.2.1).mp h (ε*(c*c)) (by positivity)
  refine ⟨p,lt_of_le_of_lt ?_ ((div_lt_iff₀ (mul_pos i i)).mpr w)⟩
  have l (x y : ℝ) (u : a ≤ x) (z : x < y) (v : y ≤ b) :
      hi g x y-lo g x y ≤ (hi f x y-lo f x y)/(c*c) := by
    apply oscillation z.le (B.sub u v)
    intro s hs r hr
    have m := k s (Icc_subset_Icc u v hs)
    have n := k r (Icc_subset_Icc u v hr)
    have U := (h.2.1.sub u v).localBounds
    apply (le_abs_self _).trans
    rw [show g s-g r = (f r-f s)/(f s*f r) by
      have a := abs_pos.mp (i.trans_le m); have b := abs_pos.mp (i.trans_le n)
      unfold g; field_simp <;> ring,abs_div,abs_mul]
    apply (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos i i)
      (mul_le_mul m n i.le (abs_nonneg _))).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith [(U s hs).1,(U s hs).2,(U r hr).1,(U r hr).2]
  rw [(p182_l03 p (f := g)).2,(p182_l03 p (f := f)).2]
  have D (q : Part a b) (w : ℝ → ℝ → ℝ) :
      q.sum w/(c*c) = q.sum (fun x y => w x y/(c*c)) := by
    clear * - q c w
    induction q with
    | point => simp [Part.sum]
    | cell => simp only [Part.sum]; ring
    | join _ _ u v => rw [Part.sum,Part.sum,add_div,u,v]
  rw [D]; exact p.mono (p.test l)
abbrev ReciprocalAwayFromZero := @exercise_3_3_5 -- 159:87-89

theorem exercise_3_3_6 (h : RI f a b) :
    RI (fun x => max (f x) 0) a b ∧ RI (fun x => min (f x) 0) a b ∧
    area f a b = area (fun x => max (f x) 0) a b + area (fun x => min (f x) 0) a b := by
  have t := (theorem_3_3_5 h).1
  have i : RI (fun x => max (f x) 0) a b :=
    (p188_l43 ((theorem_3_3_1 h t).1.scale (1/2)).1 fun x _ => by
      rcases le_total (f x) 0 with e|e <;> simp [max_eq_left,max_eq_right,e,abs_of_nonpos,abs_of_nonneg] <;> ring).1
  have j := p188_l43 (h.sub i).1 (g := fun x => min (f x) 0)
    (fun x _ => by linarith [max_add_min (f x) 0])
  exact ⟨i,j.1,by rw [j.2,(h.sub i).2]; ring⟩
abbrev SplitIntoSignedParts := @exercise_3_3_6 -- 160:3-25

theorem p149_l22 (i : RI g a b) (h : ∀ t ∈ Icc a b, 0 ≤ g t)
    (j : RI f a b) (k : Bounds f a b x y) :
    x*area g a b ≤ area (fun t => f t*g t) a b ∧ area (fun t => f t*g t) a b ≤ y*area g a b := by
  rw [← (i.scale x).2,← (i.scale y).2]
  exact ⟨(i.scale x).1.mono (j.mul i) fun t ht => mul_le_mul_of_nonneg_right (k t ht).1 (h t ht),
    (j.mul i).mono (i.scale y).1 fun t ht => mul_le_mul_of_nonneg_right (k t ht).2 (h t ht)⟩
abbrev WeightedIntegralBetweenExtremeMultiples := @p149_l22 -- 149:14-36

theorem theorem_3_3_7 (j : ContinuousOn f (Icc a b)) (i : RI g a b)
    (h : ∀ t ∈ Icc a b, 0 ≤ g t) :
    ∃ c ∈ Icc a b, area (fun t => f t*g t) a b = f c*area g a b := by
  obtain ⟨x,hx,l⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr i.1) j
  obtain ⟨y,hy,r⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr i.1) j
  obtain ⟨L,R⟩ := p149_l22 i h (lemma_5_2_7 i.1 j) (x := f x) (y := f y) (fun _ t => ⟨l t,r t⟩)
  rcases (i.nonneg h).eq_or_lt with e|e
  · exact ⟨x,hx,by rw [← e] at L R ⊢; linarith⟩
  obtain ⟨c,hc,t⟩ := isPreconnected_Icc.intermediate_value hx hy j
    (show area (fun t => f t*g t) a b / area g a b ∈ Icc (f x) (f y)
      from ⟨(le_div_iff₀ e).mpr L,(div_le_iff₀ e).mpr R⟩)
  exact ⟨c,hc,(div_eq_iff e.ne').mp t.symm⟩
abbrev FirstWeightedMeanValue := @theorem_3_3_7 -- 149:3-50

theorem p149_l34 (j : ContinuousOn f (Icc a b)) (i : RI g a b)
    (h : ∀ t ∈ Icc a b, 0 ≤ g t) (k : area g a b = 0) (c : ℝ) :
    area (fun t => f t*g t) a b = f c * area g a b := by
  obtain ⟨_,_,w⟩ := theorem_3_3_7 j i h
  rw [w,k,mul_zero,mul_zero]
abbrev ZeroMassMakesEveryPointWork := @p149_l34 -- 149:34-36

def p149_l51 (f g : ℝ → ℝ) (a b : ℝ) := area (fun t => f t*g t) a b / area g a b
abbrev WeightedAverage := p149_l51 -- 149:37-62

theorem p149_l46 (j : ContinuousOn f (Icc a b)) (i : RI g a b)
    (h : ∀ t ∈ Icc a b, 0 ≤ g t) (k : area g a b ≠ 0) :
    0 < area g a b ∧ ∃ c ∈ Icc a b, WeightedAverage f g a b = f c := by
  obtain ⟨c,hc,t⟩ := theorem_3_3_7 j i h
  exact ⟨lt_of_le_of_ne (i.nonneg h) k.symm,c,hc,(div_eq_iff k).mpr t⟩
abbrev PositiveMassAndAttainedAverage := @p149_l46 -- 149:46-50

theorem p149_l52 (e : a < b) (f : ℝ → ℝ) :
    WeightedAverage f (fun _ => 1) a b = 1/(b-a)*area f a b := by
  simp [WeightedAverage,p149_l51,(example_5_1_11 e.le 1).2,div_eq_mul_inv,mul_comm]
abbrev UnitWeightIsOrdinaryAverage := @p149_l52 -- 149:51-58

theorem exercise_3_3_7_a : WeightedAverage id id 0 1 = 2/3 ∧
    (2/3:ℝ) ∈ Icc (0:ℝ) 1 ∧ id (2/3:ℝ) = 2/3 := by
  have h : Has id 0 1 (1/2) := exercise_5_1_2
  unfold WeightedAverage p149_l51
  rw [h.2,show (fun t : ℝ => id t*id t) = (fun t => t^2) by ext; simp [sq],example_5_3_2]
  norm_num
abbrev LinearWeightCentroid := exercise_3_3_7_a -- 160:26-31

theorem exercise_3_3_7_b : area (fun t => t^2) (-1) 1 ≠ 0 ∧
    WeightedAverage sin (fun t => t^2) (-1) 1 = 0 ∧ (0:ℝ) ∈ Icc (-1:ℝ) 1 ∧ sin 0 = 0 := by
  have i := ((exercise_5_1_13 (show (-1:ℝ) ≤ 1 by norm_num) _).mpr (exercise_3_1_4 _ _)).2
  have w := oddCancel zero_le_one (lemma_5_2_7 (by norm_num)
    (show ContinuousOn (fun t => sin t*t^2) (Icc (-1:ℝ) 1) by fun_prop)) (by intro x _; simp)
  norm_num [WeightedAverage,p149_l51,i,w]
abbrev QuadraticWeightOddSine := exercise_3_3_7_b -- 160:32-34

theorem exercise_3_3_7_c :
    let u := (exp 1-2)/(exp 1-1)
    area exp 0 1 ≠ 0 ∧ WeightedAverage (fun t => t^2) exp 0 1 = u ∧
    √u ∈ Icc (0:ℝ) 1 ∧ (√u)^2 = u := by
  intro u
  have e : 2 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have k := everywhere continuous_exp hasDerivAt_exp 0 1
  have l := everywhere (f := fun t => t^2*exp t) (F := fun t => (t^2-2*t+2)*exp t)
    (by fun_prop) (by
      intro t
      convert! (((((hasDerivAt_id' t).fun_pow 2).sub ((hasDerivAt_id' t).const_mul 2)).add_const 2).mul
        (hasDerivAt_exp t)) using 1
      norm_num; ring) 0 1
  have v : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have z : u ≤ 1 := (div_le_iff₀ (by linarith : 0 < exp 1-1)).mpr (by linarith)
  refine ⟨by rw [k,exp_zero]; linarith,?_,⟨sqrt_nonneg _,by simpa using sqrt_le_sqrt z⟩,sq_sqrt v⟩
  unfold WeightedAverage p149_l51 u; rw [l,k,exp_zero]; ring
abbrev ExponentialWeightQuadraticMean := exercise_3_3_7_c -- 160:35-37

end Trench.IntroductionToRealAnalysis.Chapter03
