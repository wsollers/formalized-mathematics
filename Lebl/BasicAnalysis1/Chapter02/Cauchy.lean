import Lebl.BasicAnalysis1.Chapter02.Envelopes

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y z : Sequence} {a : ℝ}

theorem definition_2_4_1 : CauchySeq x ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ i ≥ M, ∀ j ≥ M, |x i - x j| < ε := by
  simp only [Metric.cauchySeq_iff,Real.dist_eq]
abbrev PairwiseTailCriterion := @definition_2_4_1
theorem example_2_4_2 : CauchySeq reciprocal := example_2_1_4.cauchySeq
abbrev ReciprocalCauchy := example_2_4_2
theorem example_2_4_3 : ¬CauchySeq swing := by
  intro h
  obtain ⟨M,hM⟩ := definition_2_4_1.mp h 2 (by norm_num)
  have := hM (odds M) (by unfold odds; omega) (evens M) (by unfold evens; omega)
  norm_num only [swingOdd,swingEven] at this
  norm_num at this
abbrev SignsNotCauchy := example_2_4_3

theorem proposition_2_4_4 (h : CauchySeq x) : bounded x := by
  obtain ⟨M,hM⟩ := definition_2_4_1.mp h 1 zero_lt_one
  have b : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun i => |x i|) := by
    refine ⟨1+|x M|,eventually_atTop.mpr ⟨M,fun i hi => ?_⟩⟩
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans
      ((abs_abs_sub_abs_le_abs_sub _ _).trans (hM i hi M le_rfl).le)))
  obtain ⟨B,hB⟩ := b.bddAbove_range
  exact ⟨B,fun i => hB (mem_range_self i)⟩
abbrev CauchyBound := @proposition_2_4_4

theorem theorem_2_4_5 : CauchySeq x ↔ conv x := by
  refine ⟨fun h => ?_,fun ⟨_,t⟩ => t.cauchySeq⟩
  obtain ⟨a,φ,m,t⟩ := theorem_2_3_8 (proposition_2_4_4 h)
  exact ⟨a,tendsto_nhds_of_cauchySeq_of_subseq h m.tendsto_atTop t⟩
abbrev RealCauchyCriterion := @theorem_2_4_5

theorem remark_2_4_6 {E : Type*} [MetricSpace E] : CompleteSpace E ↔
    ∀ u : ℕ → E, CauchySeq u → ∃ a, Tendsto u atTop (𝓝 a) :=
  ⟨fun c _ h => by letI := c; exact cauchySeq_tendsto_of_complete h,
    Metric.complete_of_cauchySeq_tendsto⟩
abbrev SequentialCompleteness := @remark_2_4_6

def p086_l20 (q : ℕ → ℚ) :=
  ∀ ε : ℚ, 0 < ε → ∃ M, ∀ i ≥ M, ∀ j ≥ M, |q i-q j| < ε
abbrev RatCauchy := p086_l20
theorem ratCauchyOfReal {q : ℕ → ℚ} (h : Lim (fun i => q i) a) : RatCauchy q := by
  intro ε e
  obtain ⟨M,hM⟩ := definition_2_4_1.mp h.cauchySeq ε (by exact_mod_cast e)
  exact ⟨M,fun i hi j hj => by exact_mod_cast hM i hi j hj⟩

theorem p085_l51 :
    (∀ q, RatCauchy q → conv (fun i => (q i : ℝ))) ∧
    (∀ a, ∃ q, RatCauchy q ∧ Lim (fun i => q i) a) ∧
    (∀ S : Set ℝ, S.Nonempty → BddAbove S → IsLUB S (sSup S)) := by
  refine ⟨fun q h => theorem_2_4_5.mp (definition_2_4_1.mpr ?_),fun a => ?_,
    fun _ => isLUB_csSup⟩
  · intro ε e
    obtain ⟨r,p,u⟩ := exists_rat_btwn e
    obtain ⟨M,hM⟩ := h r (by exact_mod_cast p)
    refine ⟨M,fun i hi j hj => lt_trans ?_ u⟩
    exact_mod_cast hM i hi j hj
  · obtain ⟨q,_,_,h⟩ := Real.exists_seq_rat_strictMono_tendsto a
    exact ⟨q,ratCauchyOfReal h,h⟩
abbrev RationalCompletionProperty := p085_l51

theorem p085_l57 (h : CauchySeq x) (j : ℕ) : Lim (fun i => |x (i+j)-x i|) 0 := by
  obtain ⟨a,t⟩ := theorem_2_4_5.mp h
  simpa [Function.comp_def] using ((t.comp (tendsto_add_atTop_nat j)).sub t).abs
abbrev FixedOffsetsShrink := @p085_l57
theorem p085_l59 : ¬CauchySeq harmonicPartial ∧
    ∀ j : ℕ, Lim (fun i => |harmonicPartial (i+j)-harmonicPartial i|) 0 := by
  refine ⟨mt theorem_2_4_5.mp example_2_1_12.2.2.2,fun j => exercise_2_1_7_a.mp ?_⟩
  induction j with
  | zero => simp [Lim,tendsto_const_nhds]
  | succ j ih =>
    have t := ih.add (example_2_1_4.comp (tendsto_add_atTop_nat (j+1)))
    rw [add_zero] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,Nat.add_assoc]
    rw [show harmonicPartial (i+(j+1)) = harmonicPartial (i+j) + reciprocal (i+(j+1)) from
      Finset.sum_range_succ ..]; ring
abbrev HarmonicOffsetsInsufficient := p085_l59

theorem exercise_2_4_1 : CauchySeq (fun i => (idx i^2-1)/idx i^2) := by
  apply definition_2_4_1.mpr
  intro ε e
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  have b (i : ℕ) (hi : M ≤ i) : 0 < 1/idx i^2 ∧ 1/idx i^2 < ε := by
    have k : 1 ≤ idx i := by simp [idx]
    have u : (M:ℝ) ≤ i := by exact_mod_cast hi
    have l : (i:ℝ) < idx i := by simp [idx]
    exact ⟨by have := idxPos i; positivity, (div_lt_iff₀ (by have := idxPos i; positivity)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ e).mp (by nlinarith))⟩
  refine ⟨M,fun i hi j hj => ?_⟩
  rw [sub_div,sub_div,div_self (pow_ne_zero _ (idxPos i).ne'),div_self (pow_ne_zero _ (idxPos j).ne'),abs_lt]
  constructor <;> linarith [b i hi,b j hj]
abbrev DirectQuadraticCauchy := exercise_2_4_1

theorem p086_l14 (c : ℝ) (h : c ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), c^i = (1-c^(n+1))/(1-c) := by
  rw [geom_sum_eq h,← neg_div_neg_eq (1-c^(n+1)) (1-c),neg_sub,neg_sub]
abbrev FiniteGeometricHint := p086_l14

theorem exercise_2_4_2 (p : 0 < a) (q : a < 1)
    (h : ∀ i, |x (i+2)-x (i+1)| ≤ a*|x (i+1)-x i|) : CauchySeq x := by
  apply cauchySeq_of_le_geometric a |x 1-x 0| q
  intro n; rw [dist_comm,Real.dist_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    apply (h n).trans
    rw [pow_succ',← mul_assoc,mul_comm _ a,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih p.le
abbrev SuccessiveContraction := @exercise_2_4_2

theorem exercise_2_4_3 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (dense : ∀ a b : F, a < b → ∃ r : ℚ, a < r ∧ (r:F) < b)
    (complete : ∀ q, RatCauchy q → ∃ a : F, ∀ ε : F, 0 < ε →
      ∃ M, ∀ i ≥ M, |(q i : F) - a| < ε)
    (S : Set F) (ne : S.Nonempty) (bd : BddAbove S) : ∃ a, IsLUB S a := by
  let D := {z : ℝ | ∃ q : ℚ, z = q ∧ ∃ s ∈ S, (q:F) < s}
  obtain ⟨s,hs⟩ := ne
  obtain ⟨u,hu⟩ := bd
  obtain ⟨l,_,ls⟩ := dense (s-1) s (by simp)
  obtain ⟨v,uv,_⟩ := dense u (u+1) (by simp)
  have dn : D.Nonempty := ⟨l,l,rfl,s,hs,ls⟩
  have db : BddAbove D := by
    refine ⟨v,?_⟩
    rintro _ ⟨r,rfl,w,hw,rw⟩
    exact_mod_cast (rw.le.trans ((hu hw).trans uv.le))
  obtain ⟨q,_,ql,t⟩ := Real.exists_seq_rat_strictMono_tendsto (sSup D)
  obtain ⟨a,g⟩ := complete q (ratCauchyOfReal t)
  refine ⟨a,fun w hw => ?_,fun b hb => ?_⟩
  · by_contra! e
    obtain ⟨r,l,k⟩ := dense a w e
    obtain ⟨r',j,o⟩ := dense r w k
    have f : (r:ℝ) < sSup D := lt_of_lt_of_le (by exact_mod_cast j : (r:ℝ) < r')
      (le_csSup db (show (r':ℝ) ∈ D from ⟨_,rfl,_,hw,o⟩))
    obtain ⟨M,hM⟩ := g (r-a) (sub_pos.mpr l)
    obtain ⟨i,hi,ri⟩ := ((eventually_ge_atTop M).and (t.eventually (lt_mem_nhds f))).exists
    have : (r:F) < q i := by exact_mod_cast ri
    linarith [(abs_lt.mp (hM i hi)).2]
  · by_contra! e
    obtain ⟨M,hM⟩ := g (a-b) (sub_pos.mpr e)
    obtain ⟨_,⟨r,rfl,w,hw,rw⟩,k⟩ := exists_lt_of_lt_csSup dn (ql M)
    have : (q M:F) < r := by exact_mod_cast k
    linarith [(abs_lt.mp (hM M le_rfl)).1,show w ≤ b from hb hw]
abbrev RationalLimitsGiveSuprema := @exercise_2_4_3

theorem exercise_2_4_4 (t : Lim y 0) (h : ∀ k m, k ≤ m → |x m-x k| ≤ y k) : CauchySeq x := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε e
  obtain ⟨M,hM⟩ := (t.eventually (gt_mem_nhds e)).exists
  exact ⟨M,fun n hn => by rw [Real.dist_eq]; exact (h M n hn).trans_lt hM⟩
abbrev OneSidedTailControl := @exercise_2_4_4

theorem exercise_2_4_5 (h : CauchySeq x)
    (s : ∀ M, (∃ i ≥ M, x i < 0) ∧ ∃ j ≥ M, 0 < x j) : Lim x 0 := by
  apply definition_2_1_2.mpr
  intro ε e
  obtain ⟨M,m⟩ := definition_2_4_1.mp h ε e
  obtain ⟨⟨i,hi,u⟩,j,hj,v⟩ := s M
  refine ⟨M,fun n hn => ?_⟩
  rw [sub_zero,abs_lt]
  constructor <;> linarith [abs_lt.mp (m n hn i hi),abs_lt.mp (m n hn j hj)]
abbrev OppositeSignsForceZero := @exercise_2_4_5

theorem exercise_2_4_6 (h : ∀ i j, |x i-x j| ≤ idx i/idx j^2) : CauchySeq x := by
  apply exercise_2_4_4 example_2_1_4
  intro k m hkm
  rw [abs_sub_comm]
  exact (h k m).trans ((div_le_div_iff₀ (pow_pos (idxPos _) _) (idxPos k)).mpr
    (by nlinarith [idxMono hkm,idxPos k]))
abbrev AsymmetricDistanceEstimate := @exercise_2_4_6
theorem p086_l52 (h : ∀ i j, |x i-x j| ≤ idx i/idx j^2) : ∀ i, x i = x 0 := by
  have t (i) : Lim x (x i) := by
    have u : Lim (fun j => idx i / idx j^2) 0 := by
      simpa [reciprocal,div_pow,div_eq_mul_inv] using (example_2_1_4.pow 2).const_mul (idx i)
    exact proposition_2_2_10 u (fun j => by rw [abs_sub_comm]; exact h i j)
  exact fun i => tendsto_nhds_unique (t i) (t 0)
abbrev AsymmetricEstimateForcesConstant := @p086_l52

theorem exercise_2_4_7 (h : CauchySeq x) (g : ∃ᶠ i in atTop, x i = a) : Lim x a := by
  apply definition_2_1_2.mpr
  intro ε e
  obtain ⟨M,m⟩ := definition_2_4_1.mp h ε e
  obtain ⟨i,hi,rfl⟩ := frequently_atTop.mp g M
  exact ⟨M,fun n hn => m n hn i hi⟩
abbrev RepeatedValueLimit := @exercise_2_4_7

theorem exercise_2_4_8 : ∃ u : Sequence, CauchySeq u ∧
    ¬∀ᶠ i in atTop, |u (i+2)-u (i+1)| ≤ |u (i+1)-u i| := by
  let u : Sequence := fun i => reciprocal (i/2)
  have t : Lim u 0 := example_2_1_4.comp (show Tendsto (fun i : ℕ => i/2) atTop atTop from
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨2*k,fun i hi => by omega⟩)
  refine ⟨u,t.cauchySeq,?_⟩
  intro g
  obtain ⟨N,hN⟩ := eventually_atTop.mp g
  have d := hN (2*N) (by omega)
  simp only [u,show (2*N+2)/2 = N+1 by omega,show (2*N+1)/2 = N by omega,
    show 2*N/2 = N by omega,sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at d
  exact (one_div_lt_one_div_of_lt (idxPos N) (show idx N < idx (N+1) by simp [idx])).ne d
abbrev RepeatedPairsCounterexample := exercise_2_4_8

theorem exercise_2_4_9 (t : Lim y 0) (s : Lim z 0)
    (h : ∀ i j, |x i-x j| ≤ y i+z j) : CauchySeq x := by
  apply definition_2_4_1.mpr
  intro ε e
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((t.eventually (gt_mem_nhds (half_pos e))).and
    (s.eventually (gt_mem_nhds (half_pos e))))
  exact ⟨M,fun i hi j hj => (h i j).trans_lt (by linarith [(hM i hi).1,(hM j hj).2])⟩
abbrev SeparateNullControls := @exercise_2_4_9

end Lebl.BasicAnalysis1.Chapter02
