import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Applications
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Arguments
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Radii

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Real
open scoped Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {T : Track U} {θ : ℝ → ℝ}

theorem exercise_5_3_8 {r : ℝ} (h : 1 < r) (d : Holomorphic f (ball 0 r \ {1}))
    (b : SimplePole f 1) (e : Res f 1 = 1) : Tendsto (taylor f 0) atTop (𝓝 (-1)) := by
  have m : (1:ℂ) ∈ ball (0:ℂ) r := by simpa [mem_ball] using h
  let H := fun z => (z-1)*f z
  have D : Holomorphic H (ball 0 r \ {1}) :=
    fun z hz => (differentiableAt_fun_id.sub_const _).mul (d z hz)
  have L : Tendsto H (𝓝[≠] 1) (𝓝 1) := by simpa only [e] using p133_l33 b
  obtain ⟨F,A,j⟩ := theorem_5_2_2 isOpen_ball m D (boundedLimit L)
  have J : F 1 = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (A 1 m).continuousAt.continuousWithinAt.tendsto L ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds m),self_mem_nhdsWithin] with z hz n
    exact (j ⟨hz,n⟩).symm
  let G := dslope F 1
  have k : DifferentiableOn ℂ G (ball 0 r) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds m)).mpr ((p027_l15 isOpen_ball).mp A)
  have s : ball (0:ℂ) 1 ⊆ ball 0 r \ {1} := fun z hz =>
    ⟨ball_subset_ball h.le hz,by rintro rfl; simp at hz⟩
  have q : DifferentiableOn ℂ f (ball 0 1) := fun _ hz => (d _ (s hz)).differentiableWithinAt
  have t : Expands G (fun n => taylor f 0 n+1) 0 (ENNReal.ofReal 1) := by
    intro z hz
    rw [diskReal] at hz
    have n : z ≠ 1 := (s hz).2
    have B : G z = f z+(1-z)⁻¹ := by
      rw [show G z = dslope F 1 z from rfl,dslope_of_ne F n,slope_def_field,J,← j (s hz)]
      unfold H
      field_simp [sub_ne_zero.mpr n,sub_ne_zero.mpr n.symm]
      <;> ring
    rw [B]
    unfold OrderedSum p041_l11
    simpa [Term,p041_l06,add_mul,Pi.add_def] using! (((theorem_3_3_1 q).1 z hz).add
      (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz))).tendsto_sum_nat
  have c : Tendsto (fun n => taylor f 0 n+1) atTop (𝓝 0) := by
    have a : (fun n => taylor f 0 n+1) = taylor G 0 := funext fun n =>
      (corollary_2_4_3 t (by simp) n).2.2
    rw [a]
    simpa using ((theorem_3_3_1 k).1 1 m).summable.tendsto_atTop_zero
  simpa using c.sub_const 1
abbrev UnitPoleCoefficientLimit := @exercise_5_3_8

theorem exercise_5_3_9_a {R r : ℝ} (h : 0 < R) (j : R < r)
    (d : Holomorphic f {z | R < ‖z‖}) :
    ResidueAtInfinity f = -τ⁻¹ * circleIntegral f 0 r := by
  let g := fun z : ℂ => -(z^2)⁻¹*f z⁻¹
  have D : Holomorphic g (ball 0 R⁻¹ \ {0}) := by
    intro z hz
    have n : z ≠ 0 := hz.2
    have v : R < ‖z⁻¹‖ := by
      rw [norm_inv,lt_inv_comm₀ h (norm_pos_iff.mpr n)]
      exact mem_ball_zero_iff.mp hz.1
    exact (((differentiableAt_fun_id.pow 2).inv (pow_ne_zero _ n)).neg).mul
      ((d _ v).comp z (differentiableAt_fun_id.inv n))
  have a := h.trans j
  have E : circleIntegral g 0 r⁻¹ = -circleIntegral f 0 r := by
    let F := fun t => deriv (circleMap 0 r) t * f (circleMap 0 r t)
    have u := intervalIntegral.integral_comp_sub_left F (a := 0) (b := 2*π) (2*π)
    rw [sub_self,sub_zero] at u
    simp only [circleIntegral,smul_eq_mul]
    rw [← u,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    have w : circleMap 0 r (2*π-t) = (circleMap 0 r⁻¹ t)⁻¹ := by
      simp [circleMap_zero,sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I,← mul_assoc]; ring
    have n : circleMap 0 r⁻¹ t ≠ 0 := circleMap_ne_center (inv_ne_zero a.ne')
    unfold F g
    dsimp only
    rw [deriv_circleMap,deriv_circleMap,w]
    field_simp
    <;> ring
  rw [ResidueAtInfinity,p136_l03,← p131_l24 D (inv_pos.mpr a) ((inv_lt_inv₀ a h).mpr j),
    E,mul_neg,neg_mul]
abbrev ExteriorCircleResidue := @exercise_5_3_9_a

theorem exercise_5_3_9_b (S : Finset ℂ) (d : Holomorphic f (↑S : Set ℂ)ᶜ) :
    ResidueAtInfinity f + ∑ z ∈ S, Res f z = 0 := by
  obtain ⟨R,h,b⟩ := S.finite_toSet.isBounded.subset_ball_lt 0 0
  let r := R+1
  have j : R < r := lt_add_one _
  have m := h.trans j
  have s : (↑S : Set ℂ) ⊆ ball 0 r := b.trans (ball_subset_ball j.le)
  have t : Holomorphic f {z | R < ‖z‖} :=
    fun z hz => d z fun v => (mem_ball_zero_iff.mp (b v)).not_ge (le_of_lt hz)
  obtain ⟨A,N,_⟩ := circleData (p := (0:ℂ)) m (subset_univ _)
  have E := theorem_5_3_2 S isOpen_univ (subset_univ _) (subset_univ _) A.1 N (by
    rw [roundTrace]
    exact fun z hz => ⟨trivial,fun v => (mem_ball.mp (s v)).ne (mem_sphere.mp hz)⟩)
    (by simpa [Set.diff_eq] using d : Holomorphic f (univ \ ↑S))
  rw [roundAlong] at E
  have w (z) (hz : z ∈ S) :
      Winding (roundChain m (sphere_subset_closedBall.trans (subset_univ _))
        (p := (0:ℂ))) z * Res f z = Res f z := by
    rw [(exercise_4_1_6 m (sphere_subset_closedBall.trans (subset_univ _))).1 (s hz),one_mul]
  rw [Finset.sum_congr rfl w] at E
  rw [exercise_5_3_9_a h j t,neg_mul,E,neg_add_cancel]
abbrev GlobalResidueBalance := @exercise_5_3_9_b

lemma logPeriod (h : MapsTo T.curve (Icc T.start T.stop) (Good f))
    {L : ℝ → ℂ} (l : follows (f ∘ T.curve) 0 T.start T.stop L) :
    T.run (ld f) = L T.stop - L T.start := by
  let I := Icc T.start T.stop
  let A := T.curve '' I
  let V := fun z : ℂ => ball z ‖z‖
  have d : A ⊆ Good f := mapsTo_iff_image_subset.mp h
  have c : ContinuousOn f A := fun _ hz => (d hz).1.continuousAt.continuousWithinAt
  have u : ContinuousOn (f ∘ T.curve) I := c.comp (p052_l28 T.path) (mapsTo_image _ _)
  have v : ContinuousOn (ld f) A :=
    fun _ hz => (regularLD (d hz)).continuousAt.continuousWithinAt
  have s := T.path.lt.le
  have k := exercise_4_1_5 s u (V := V) (fun _ => isOpen_ball) (by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_iUnion.mpr ⟨_,mem_ball_self (norm_pos_iff.mpr (h ht).2)⟩)
  have aux {t} (q : CutUp (fun x y => ∃ i, MapsTo (f ∘ T.curve) (Icc x y) (V i)) T.start t)
      (b : t ≤ T.stop) : T.start ≤ t ∧ Line T.curve T.start t (ld f) = L t - L T.start := by
    induction q with
    | start => simp [Line,definition_3_1_3]
    | @step x y _ lt m ih =>
      obtain ⟨a,r⟩ := ih (lt.le.trans b)
      obtain ⟨i,mi⟩ := m
      have j := mi (left_mem_Icc.mpr lt.le)
      obtain ⟨B,D,E⟩ := p093_l25 (U := V i) isOpen_ball
        ⟨_,j,(convex_ball i _).starConvex j⟩ (p := 0) (by simp [V,mem_ball])
      have sub : Icc x y ⊆ I := Icc_subset_Icc a b
      have C : ContinuousOn B (V i) := fun w hw => (D w hw).continuousAt.continuousWithinAt
      have e := differenceConstant isPreconnected_Icc (l.1.mono sub)
        (C.comp (u.mono sub) mi) (fun t ht => (l.2 t (sub ht)).trans
          (p092_l14.mp (E _ (mi ht))).symm) (right_mem_Icc.mpr lt.le) (left_mem_Icc.mpr lt.le)
      let W := A ∩ f ⁻¹' V i
      have P : Primitive (B ∘ f) (ld f) W := by
        intro z hz
        simpa [ld,poleAt,div_eq_mul_inv,mul_comm] using
          (D _ hz.2).comp z (d hz.1).1.differentiableAt.hasDerivAt
      have J : MapsTo T.curve (Icc x y) W :=
        fun t ht => ⟨mem_image_of_mem _ (sub ht),mi ht⟩
      refine ⟨a.trans lt.le,?_⟩
      rw [← lineSplit T.path v (left_mem_Icc.mpr s) ⟨a,lt.le.trans b⟩ ⟨a.trans lt.le,b⟩,
        r,theorem_3_2_3 (Pieces.sub T.path a lt b) J (v.mono inter_subset_left) P]
      simp only [Function.comp_apply] at e ⊢
      linear_combination -e
  exact (aux k le_rfl).2

theorem p137_l16 (a : T.closed) (h : MapsTo T.curve (Icc T.start T.stop) (Good f))
    (v : liftArg (f ∘ T.curve) 0 T.start T.stop θ) :
    T.run (ld f) = I * ((θ T.stop:ℂ)-θ T.start) := by
  have c : ContinuousOn f (Good f) := fun _ hz => hz.1.continuousAt.continuousWithinAt
  rw [logPeriod h (v.complex (c.comp (p052_l28 T.path) h))]
  simp only [logPath,Function.comp_apply,show T.curve T.start = T.curve T.stop from a]
  ring
abbrev LogarithmicPeriod := @p137_l16

theorem p137_l27 (a : T.closed) (h : MapsTo T.curve (Icc T.start T.stop) (Good f))
    (v : liftArg (f ∘ T.curve) 0 T.start T.stop θ) :
    τ⁻¹*T.run (ld f) = (AngleIndex θ T.start T.stop : ℂ) := by
  rw [p137_l16 a h v,AngleIndex,definition_4_5_4,τ]
  push_cast
  field_simp [Real.pi_ne_zero,I_ne_zero]
  <;> ring
abbrev ImageLoopIndex := @p137_l27

theorem exercise_5_4_3 :
    circleIntegral (fun z : ℂ => z^3/(2*z^2+1)) 0 1 = -τ/4 := by
  let P := fun z : ℂ => 2*z^2+1
  let Q := fun z : ℂ => 2*z^2
  have D : Holomorphic P univ := by intro z _; unfold P; fun_prop
  have E : Holomorphic Q univ := by intro z _; unfold Q; fun_prop
  have b (z) (hz : z ∈ sphere (0:ℂ) 1) : ‖Q z-P z‖ < ‖Q z‖ := by
    have h : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    norm_num [Q,P,norm_mul,norm_pow,h]
  have n (z) (hz : z ∈ sphere (0:ℂ) 1) : P z ≠ 0 :=
    fun t => by simpa [t] using b z hz
  have v : ZeroOfOrder Q 0 2 := ⟨by decide,analytic isOpen_univ E 0 trivial,
    (factorIff isOpen_univ E trivial).mpr ⟨fun _ => 2,fun _ _ => differentiableAt_const _,
      by norm_num,by simp [Q,mul_comm]⟩⟩
  have t : count P (ball 0 1) = 2 := by
    rw [← strictDisc isOpen_univ one_pos (subset_univ _) E D b]
    simpa using countOnly (mem_ball_self one_pos)
      (fun z _ => analytic isOpen_univ E z trivial) v (by intro z _; simp [Q])
  obtain ⟨a,u,l⟩ := circleData (p := (0:ℂ)) one_pos (subset_univ _)
  have m := p138_l08 isOpen_univ a u D (by rwa [roundTrace]) 2
  rw [roundAlong,l] at m
  have K := (discSupport isOpen_univ one_pos (subset_univ _) D n).2.1
  have S : ∑ z ∈ support P (ball 0 1), (multiplicity P z:ℂ)*z^2 =
      (count P (ball 0 1):ℂ) * (-1/2) := by
    rw [count,Int.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    have e : 2*z^2+1 = 0 := ((K z).mp hz).2
    rw [show z^2 = -1/2 by linear_combination e/2]
  rw [S,t] at m
  have H (z : ℂ) : deriv P z = 4*z := by
    have k := ((((hasDerivAt_id' z).pow 2).const_mul 2).add_const 1).deriv
    change deriv P z = _ at k
    rw [k]
    push_cast
    ring
  rw [circleIntegral.integral_congr (g := fun z => (1/4:ℂ)*(z^2*(deriv P z/P z)))
    zero_le_one (by intro z _; dsimp only; rw [H,exercise_5_4_3_hint]; unfold P; ring),
    circleIntegral.integral_const_mul]
  have A := congrArg (fun x : ℂ => τ*x) m
  rw [mul_inv_cancel_left₀ tau_ne] at A
  rw [A]
  push_cast
  ring
abbrev CubicOverQuadraticPeriod := exercise_5_4_3

theorem p139_l15 {ε : ℂ} (v : ε ≠ 0) (h : ‖ε‖ < 1) :
    let F := fun z : ℂ => (z-ε)/(z+ε)
    SimpleZero F ε ∧ SimplePole F (-ε) ∧
      ∀ z ∈ sphere (0:ℂ) 1, ‖F z-1‖ ≤ 2*‖ε‖/(1-‖ε‖) := by
  intro F
  have k (a : ℂ) (n : a ≠ 0) : SimpleZero (fun z => (z-a)/(z+a)) a := by
    have t : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero n
    have A : AnalyticAt ℂ (fun z => z+a) a := analyticAt_id.add analyticAt_const
    have B := (show AnalyticAt ℂ (fun z => z-a) a from analyticAt_id.sub analyticAt_const).div A t
    exact ⟨one_pos,B,B.analyticOrderAt_eq_natCast.mpr
      ⟨fun z => (z+a)⁻¹,A.inv t,inv_ne_zero t,
        Eventually.of_forall fun z => by simp [div_eq_mul_inv]⟩⟩
  refine ⟨k ε v,?_,fun z hz => ?_⟩
  · simpa [F,Pi.inv_def,sub_neg_eq_add,sub_eq_add_neg] using p126_l37 (k (-ε) (neg_ne_zero.mpr v))
  have w : 1-‖ε‖ ≤ ‖z+ε‖ := by
    simpa [show ‖z‖ = 1 by simpa [mem_sphere] using hz] using norm_sub_norm_le z (-ε)
  have N := norm_pos_iff.mp ((sub_pos.mpr h).trans_le w)
  rw [show F z-1 = -(2*ε)/(z+ε) by unfold F; field_simp; ring,norm_div,norm_neg,norm_mul]
  norm_num
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr h) w
abbrev CancellingZeroAndPole := @p139_l15

theorem p141_l46 :
    let Q := fun z : ℂ => z^4 + 24*z^2
    let w : ℂ := Real.sqrt 24*I
    ZeroOfOrder Q 0 2 ∧ 1 < ‖w‖ ∧ ∀ z, Q z = 0 ↔ z = 0 ∨ z = w ∨ z = -w := by
  intro Q w
  have E (z : ℂ) : Q z = z^2*(z^2+24) := by unfold Q; ring
  have d : Holomorphic Q univ := by intro z _; unfold Q; fun_prop
  refine ⟨⟨by decide,analytic isOpen_univ d 0 trivial,(factorIff isOpen_univ d trivial).mpr
    ⟨fun z => z^2+24,by intro z _; fun_prop,by norm_num,by simpa using E⟩⟩,?_,fun z => ?_⟩
  · rw [show ‖w‖ = Real.sqrt 24 by simp [w,norm_mul,abs_of_nonneg (Real.sqrt_nonneg _)]]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 24),Real.sqrt_nonneg 24]
  have t : w^2 = -24 := by
    rw [show w = (Real.sqrt 24:ℂ)*I from rfl,mul_pow,I_sq,← ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [E,← sq_eq_sq_iff_eq_or_eq_neg,t]
  simp [add_eq_zero_iff_eq_neg]
abbrev AuxiliaryQuarticZeros := p141_l46

theorem p141_l68 {z : ℂ} (e : z^4+12*z^3+24*z^2+4*z+6 = 0) : ‖z‖ < 10 := by
  by_contra! h
  have t : 4 ≤ ‖z+6‖ := by
    have j := norm_sub_norm_le z (-6)
    norm_num at j
    linarith
  have k : 4 ≤ ‖(z+6)^2-12‖ := by
    have j := norm_sub_norm_le ((z+6)^2) 12
    norm_num [norm_pow] at j
    nlinarith
  have b : z^2*((z+6)^2-12) = -(4*z+6) := by linear_combination e
  have m := norm_add_le (4*z) 6
  have n := congrArg norm b
  rw [norm_mul,norm_pow,norm_neg] at n
  norm_num [norm_mul,norm_pow] at m
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg ‖z‖)]
abbrev QuarticStrictRadius := @p141_l68

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
