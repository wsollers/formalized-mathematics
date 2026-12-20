import Trench.IntroductionToRealAnalysis.Chapter03.Forcing

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {h u v f g d U V p : ℝ → ℝ} {A B a b W : ℝ}

theorem decreasing_ratio (F : ContinuousOn f (Ici 0)) (G : ContinuousOn g (Ici 0))
    (H : Conv f 0 atTop) (P : ∀ x ≥ 1, 0 < u x) (Q : ∀ x ≥ 1, g x = f x*u x)
    (D : DerivativesOn u d (Ici 1)) (J : ContinuousOn d (Ici 1)) (S : ∀ x ≥ 1, d x ≤ 0) :
    ∃ B, Tendsto (area g 0) atTop (𝓝 B) ∧
      Tendsto (fun x => (B-area g 0 x)/u x) atTop (𝓝 0) := by
  obtain ⟨L,t⟩ := H
  have i := local_cont ordConnected_Ici F
  have j := local_cont ordConnected_Ici G
  have H' : Conv f 1 atTop :=
    ⟨_,(p215_l24 i (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) (Ici_mem_atTop 0)).1.mp t⟩
  obtain ⟨K,l,r⟩ := exercise_3_4_24 (infEnd 1)
    (F.mono (Ici_subset_Ici.mpr zero_le_one)) H' D (local_cont ordConnected_Ici J) P S
  have E (x : ℝ) (e : 1 ≤ x) : area g 0 x = area g 0 1+area (fun t => f t*u t) 1 x := by
    rw [j.split (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans e)),
      (p188_l43 (j _ (mem_Ici.mpr zero_le_one) _ (mem_Ici.mpr (zero_le_one.trans e)) e)
        (g := fun t => f t*u t) (fun z hz => Q z hz.1)).2]
  refine ⟨_,(l.const_add (area g 0 1)).congr' ?_,r.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using (E x hx).symm
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx; rw [E x hx,add_sub_add_left_eq_sub]

theorem increasing_ratio (F : ContinuousOn f (Ici 0)) (G : ContinuousOn g (Ici 0))
    (H : Conv f 0 atTop) (P : ∀ x ≥ 1, 0 < u x) (Q : ∀ x ≥ 1, g x = f x*u x)
    (D : DerivativesOn u d (Ici 1)) (J : ContinuousOn d (Ici 1)) (S : ∀ x ≥ 1, 0 ≤ d x)
    (T : Tendsto u atTop atTop) :
    Tendsto (fun x => area g 0 x/u x) atTop (𝓝 0) := by
  obtain ⟨L,t⟩ := H
  have i := local_cont ordConnected_Ici F
  have j := local_cont ordConnected_Ici G
  have H' : Conv f 1 atTop :=
    ⟨_,(p215_l24 i (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) (Ici_mem_atTop 0)).1.mp t⟩
  have K := exercise_3_4_23 (infEnd 1) (F.mono (Ici_subset_Ici.mpr zero_le_one))
    H' D (local_cont ordConnected_Ici J) P S T
  have R := (T.inv_tendsto_atTop.const_mul (area g 0 1)).add K
  rw [mul_zero,zero_add] at R
  apply R.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [j.split (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hx)),
    (p188_l43 (j _ (mem_Ici.mpr zero_le_one) _ (mem_Ici.mpr (zero_le_one.trans hx)) hx)
      (g := fun t => f t*u t) (fun z hz => Q z hz.1)).2,add_div,div_eq_mul_inv (area g 0 1)]; rfl

theorem exercise_3_4_28_b (R : BasisPair p u U v V) (H : ContinuousOn h (Ici 0))
    (C : Conv (fun t => h t*v t) 0 atTop) (a b : ℝ) :
    Conv (fun t => h t*u t) 0 atTop ∧ ∃ A B,
      Tendsto (fun x => (response u v h a b 1 x-A*u x-B*v x)/u x) atTop (𝓝 0) := by
  obtain ⟨I,J,P,_⟩ := R
  have F : ContinuousOn u (Ici 0) := fun t ht => (I.1 _ ht).continuousWithinAt
  have G : ContinuousOn v (Ici 0) := fun t ht => (J.1 _ ht).continuousWithinAt
  have k (x : ℝ) (hx : 1 ≤ x) := P x (zero_lt_one.trans_le hx)
  have D : DerivativesOn (fun t => u t/v t) (fun t => -(1/v t^2)) (Ici 1) :=
    fun x hx => (k x hx).2.2.2.1.hasDerivWithinAt
  have Z := G.mono (Ici_subset_Ici.mpr zero_le_one)
  obtain ⟨K,t,w⟩ := decreasing_ratio (H.mul G) (H.mul F) C
    (fun x hx => div_pos (k x hx).1 (k x hx).2.1)
    (fun x hx => by have l := (k x hx).2.1; simp only [Pi.mul_apply]; field_simp) D
    ((continuousOn_const.div (Z.pow 2) (fun x hx => pow_ne_zero _ (k x hx).2.1.ne')).neg)
    (fun x hx => (k x hx).2.2.2.2.le)
  obtain ⟨L,l⟩ := C
  have T := (l.const_sub L).sub w
  rw [sub_self,sub_zero] at T
  refine ⟨⟨K,t⟩,a-L,b+K,T.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [coefficients I J H a b 1 (zero_le_one.trans (mem_Ici.mp hx))]
  have m := (k x hx).1
  have n := (k x hx).2.1
  unfold coeffA coeffB; simp only [Pi.mul_def]; field_simp <;> ring
abbrev PrincipalScaleRemainderForForcedSolution := @exercise_3_4_28_b -- 181:3-15

theorem exercise_3_4_28_c (R : BasisPair p u U v V) (H : ContinuousOn h (Ici 0))
    (C : Conv (fun t => h t*u t) 0 atTop) (a b : ℝ) :
    ∃ B, Tendsto (fun x => response u v h a b 1 x/v x) atTop (𝓝 B) := by
  obtain ⟨I,J,P,T⟩ := R
  have F : ContinuousOn u (Ici 0) := fun t ht => (I.1 _ ht).continuousWithinAt
  have G : ContinuousOn v (Ici 0) := fun t ht => (J.1 _ ht).continuousWithinAt
  have k (x : ℝ) (hx : 1 ≤ x) := P x (zero_lt_one.trans_le hx)
  have D : DerivativesOn (fun t => v t/u t) (fun t => 1/u t^2) (Ici 1) := by
    intro x hx
    have e := zero_le_one.trans (mem_Ici.mp hx)
    apply (((J.1 _ e).div (I.1 _ e) (k x hx).1.ne').mono (Ici_subset_Ici.mpr zero_le_one)).congr_deriv
    rw [mul_comm (V x),mul_comm (v x),(k x hx).2.2.1]
  have W : Tendsto (fun t => v t/u t) atTop atTop := by
    have L : Tendsto (fun t => u t/v t) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨T,by
        filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using div_pos (k x hx).1 (k x hx).2.1⟩
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp L
  have Z := F.mono (Ici_subset_Ici.mpr zero_le_one)
  have w := increasing_ratio (H.mul F) (H.mul G) C
    (fun x hx => div_pos (k x hx).2.1 (k x hx).1)
    (fun x hx => by have l := (k x hx).1; simp only [Pi.mul_apply]; field_simp) D
    (continuousOn_const.div (Z.pow 2) (fun x hx => pow_ne_zero _ (k x hx).1.ne'))
    (fun x _ => by positivity) W
  obtain ⟨L,l⟩ := C
  refine ⟨_,(((T.const_mul a).sub w).add (l.const_add b)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [coefficients I J H a b 1 (zero_le_one.trans (mem_Ici.mp hx))]
  have m := (k x hx).1
  have n := (k x hx).2.1
  unfold coeffA coeffB; simp only [Pi.mul_def]; field_simp <;> ring
abbrev DominantScaleLimitForForcedSolution := @exercise_3_4_28_c -- 181:16-24

theorem exercise_3_4_27_c (H : ContinuousOn h (Ici 0)) (t : Tendsto (coeffA exp h a 2) atTop (𝓝 A))
    (b : ℝ) : ∃ B,
      Tendsto (fun x => exp (2*x)*(coeffB (fun t => exp (-t)) h b 2 x-B)) atTop (𝓝 0) ∧
      Tendsto (fun x => exp x*(forced h a b x-A*exp (-x)-B*exp x)) atTop (𝓝 0) := by
  have C : Conv (fun t => h t*exp t) 0 atTop := by
    refine ⟨_,((t.const_sub a).mul_const 2).congr' (Eventually.of_forall fun x => ?_)⟩
    unfold coeffA; ring
  have D : DerivativesOn (fun x => exp (-2*x)) (fun x => exp (-2*x)*(-2)) (Ici 1) :=
    fun x _ => by simpa using (((hasDerivAt_id' x).const_mul (-2)).exp.hasDerivWithinAt (s := Ici 1))
  obtain ⟨K,_,W⟩ := decreasing_ratio (H.mul continuous_exp.continuousOn)
    (H.mul (show ContinuousOn (fun t => exp (-t)) (Ici 0) by fun_prop)) C
    (fun _ _ => exp_pos _) (fun x _ => by simp only [Pi.mul_apply]; rw [mul_assoc,← exp_add]; ring_nf) D (by fun_prop)
    (fun _ _ => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by norm_num))
  let B := b+K/2
  have L : Tendsto (fun x => exp (2*x)*(coeffB (fun t => exp (-t)) h b 2 x-B)) atTop (𝓝 0) := by
    have R := W.neg.div_const 2
    rw [neg_zero,zero_div] at R
    apply R.congr
    intro x
    rw [neg_mul,exp_neg]
    unfold B coeffB; simp only [div_inv_eq_mul,Pi.mul_def]; ring
  have R := (t.sub_const A).add L
  rw [sub_self,zero_add] at R
  refine ⟨B,L,R.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [(exercise_3_4_27_b H a b).1 x hx,two_mul,exp_add,exp_neg]
  have l := exp_pos x
  field_simp <;> ring
abbrev ExponentialCoefficientErrorAtPrincipalScale := @exercise_3_4_27_c -- 180:17-23

theorem exercise_3_4_27_d (H : ContinuousOn h (Ici 0))
    (t : Tendsto (coeffB (fun z => exp (-z)) h b 2) atTop (𝓝 B)) (a : ℝ) :
    Tendsto (fun x => forced h a b x*exp (-x)) atTop (𝓝 B) ∧
    Tendsto (fun x => (-(coeffA exp h a 2 x*exp (-x))+coeffB (fun z => exp (-z)) h b 2 x*exp x)*
      exp (-x)) atTop (𝓝 B) := by
  have C : Conv (fun t => h t*exp (-t)) 0 atTop := by
    refine ⟨_,((t.sub_const b).mul_const 2).congr' (Eventually.of_forall fun x => ?_)⟩
    unfold coeffB; ring
  have D : DerivativesOn (fun x => exp (2*x)) (fun x => exp (2*x)*2) (Ici 1) :=
    fun x _ => by simpa using (((hasDerivAt_id' x).const_mul 2).exp.hasDerivWithinAt (s := Ici 1))
  have G := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have W := increasing_ratio (H.mul (show ContinuousOn (fun z => exp (-z)) (Ici 0) by fun_prop))
    (H.mul continuous_exp.continuousOn) C (fun _ _ => exp_pos _)
    (fun x _ => by simp only [Pi.mul_apply]; rw [mul_assoc,← exp_add]; ring_nf) D (by fun_prop)
    (fun _ _ => by positivity) G
  have L := (G.inv_tendsto_atTop.const_mul a).sub (W.div_const 2)
  rw [mul_zero,zero_div,sub_zero] at L
  have l := L.add t
  have r := L.neg.add t
  rw [zero_add] at l
  rw [neg_zero,zero_add] at r
  refine ⟨l.congr' ?_,r.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [(exercise_3_4_27_b H a b).1 x hx]
    simp only [Pi.inv_apply,Function.comp_apply,id_eq,mul_two,coeffA,coeffB,Pi.mul_def,two_mul,exp_add,exp_neg]
    have z := exp_pos x
    field_simp <;> ring
  filter_upwards with x
  simp only [Pi.inv_apply,Function.comp_apply,id_eq,mul_two,coeffA,coeffB,Pi.mul_def,two_mul,exp_add,exp_neg]
  have z := exp_pos x
  field_simp <;> ring
abbrev ScaledPositionAndVelocityAgree := @exercise_3_4_27_d -- 180:24-29

end Trench.IntroductionToRealAnalysis.Chapter03
