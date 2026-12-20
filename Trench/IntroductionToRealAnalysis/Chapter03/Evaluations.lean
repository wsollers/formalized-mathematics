import Trench.IntroductionToRealAnalysis.Chapter03.Powers
import Trench.IntroductionToRealAnalysis.Chapter02.Oscillation
import Trench.IntroductionToRealAnalysis.Chapter02.Logarithms

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {f F : ℝ → ℝ} {a b p L : ℝ}

theorem tail_by_primitive (h : ContinuousOn f (Ici a)) (d : ∀ x ≥ a, HasDerivAt F (f x) x)
    (t : Tendsto F atTop (𝓝 L)) : HasTail f a (L-F a) := by
  refine ⟨fun _ e => lemma_5_2_7 e (h.mono Icc_subset_Ici_self),(t.sub_const _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  exact (primitive hx (h.mono Icc_subset_Ici_self) (fun _ hz => d _ hz.1)).symm

theorem left_by_primitive (e : a < b) (h : ContinuousOn f (Ioc a b))
    (d : ∀ x ∈ Ioc a b, HasDerivAt F (f x) x) (t : Tendsto F (𝓝[>] a) (𝓝 L)) :
    AtLeft f a b (F b-L) := by
  have S (x : ℝ) (hx : x ∈ Ioc a b) : Icc x b ⊆ Ioc a b :=
    fun _ hz => ⟨hx.1.trans_le hz.1,hz.2⟩
  refine ⟨e,fun _ hx => lemma_5_2_7 hx.2 (h.mono (S _ hx)),(t.const_sub _).congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT e] with x hx
  exact (primitive hx.2 (h.mono (S _ hx)) (fun _ hz => d _ (S x hx hz))).symm

theorem example_3_4_4 :
    let f := fun x : ℝ => (1/x)*log (1/x)
    (∀ x ≥ 1, area f 1 x = -(log x)^2/2) ∧ Tendsto (area f 1) atTop atBot := by
  intro f
  have A (x : ℝ) (hx : 1 ≤ x) : area f 1 x = -(log x)^2/2 := by
    have H : ContinuousOn f (Icc 1 x) := by
      intro y hy
      have p := zero_lt_one.trans_le hy.1
      unfold f; simp only [one_div,log_inv]; fun_prop (disch := positivity)
    rw [primitive hx H (F := fun t => -(log t)^2/2)]
    · simp
    intro t ht
    have p := zero_lt_one.trans_le ht.1
    convert! (((hasDerivAt_log p.ne').pow 2).neg.div_const 2) using 1
    simp only [f,one_div,log_inv]; ring
  refine ⟨A,?_⟩
  have t := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop).atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  apply (tendsto_neg_atTop_atBot.comp t).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [A x hx]; simp [neg_div]
abbrev LogarithmicTailEscapesDownwards := example_3_4_4 -- 164:76-104

theorem example_3_4_5 :
    LocalOn cos (Ici 0) ∧ (∀ x ≥ 0, area cos 0 x = sin x) ∧
    ¬ Conv cos 0 atTop ∧ ¬ Tendsto (area cos 0) atTop atTop ∧
    ¬ Tendsto (area cos 0) atTop atBot := by
  have A (x : ℝ) (hx : 0 ≤ x) : area cos 0 x = sin x := by
    rw [primitive hx continuous_cos.continuousOn (F := sin) (fun t _ => hasDerivAt_sin t),sin_zero,
      sub_zero]
  have B : area cos 0 =ᶠ[atTop] sin := (eventually_ge_atTop 0).mono A
  refine ⟨local_cont ordConnected_Ici continuous_cos.continuousOn,A,?_,?_,?_⟩
  · rintro ⟨L,t⟩; exact Chapter02.sinNoTail ⟨L,t.congr' B⟩
  · intro t
    obtain ⟨x,hx⟩ := ((t.congr' B).eventually (eventually_gt_atTop 1)).exists
    exact hx.not_ge (sin_le_one x)
  intro t
  obtain ⟨x,hx⟩ := ((t.congr' B).eventually (eventually_lt_atBot (-1))).exists
  exact hx.not_ge (neg_one_le_sin x)
abbrev CosineCutoffsHaveNoExtendedLimit := example_3_4_5 -- 165:3-12

theorem example_3_4_6 :
    AtLeft log 0 1 (-1) ∧ Tendsto log (𝓝[>] 0) atBot := by
  refine ⟨?_,tendsto_log_nhdsGT_zero⟩
  have u : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t : Tendsto (fun x : ℝ => x*log x-x) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_comm] using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).sub u
  have A := left_by_primitive zero_lt_one (f := log)
    (fun x hx => (continuousAt_log hx.1.ne').continuousWithinAt) (by
      intro x hx
      convert! ((hasDerivAt_id' x).mul (hasDerivAt_log hx.1.ne')).sub (hasDerivAt_id' x) using 1
      field_simp [hx.1.ne']; ring) t
  simpa using A
abbrev IntegrateUnboundedLogarithm := example_3_4_6 -- 165:13-29

def p165_l36 (f : ℝ → ℝ) (L : ℝ) := Tendsto (fun x => area f (-x) x) atTop (𝓝 L)
abbrev PrincipalValue := p165_l36 -- 165:35-43

theorem example_3_4_7 :
    PrincipalValue id 0 ∧ Tendsto (area id 0) atTop atTop ∧
    Tendsto (fun x => area id x 0) atBot atBot ∧
    ¬ ∃ L, SplitLimit id univ atBot atTop 0 L := by
  have A (x y : ℝ) (e : x ≤ y) : area id x y = y^2/2-x^2/2 := by
    apply primitive e continuous_id.continuousOn (F := fun t => t^2/2)
    intro z _
    convert! ((hasDerivAt_id' z).pow 2).div_const 2 using 1
    simp only [id_eq] <;> ring
  have T := (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ) < 2)
  have B : Tendsto (area id 0) atTop atTop := by
    apply T.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; simp [A 0 x hx]
  refine ⟨tendsto_const_nhds.congr' ?_,B,(tendsto_neg_atTop_atBot.comp
    (T.comp tendsto_neg_atBot_atTop)).congr' ?_,?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp [A (-x) x (by linarith)]
  · filter_upwards [eventually_le_atBot (0:ℝ)] with x hx; simp [A x 0 hx]
  rintro ⟨_,_,_,_,L,_,w,_⟩
  exact not_tendsto_nhds_of_tendsto_atTop B L w
abbrev SymmetricCancellationDoesNotSuffice := example_3_4_7 -- 165:30-59

theorem p165_l66_counterexample :
    let z := fun _ : ℝ => (0:ℝ)
    HasTail z 0 0 ∧ ¬ Conv (fun x => 1 * id x + 0 * z x) 0 atTop := by
  intro z
  have A : HasTail z 0 0 := by
    refine ⟨fun x hx => (example_5_1_11 hx 0).1,?_⟩
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa [z] using (example_5_1_11 hx 0).2.symm
  refine ⟨A,?_⟩
  simp only [one_mul,zero_mul,add_zero]
  rintro ⟨L,t⟩
  exact not_tendsto_nhds_of_tendsto_atTop example_3_4_7.2.1 L t
abbrev UnspecifiedSummandCanDestroyConvergence := p165_l66_counterexample -- 165:60-66

theorem exercise_3_4_4_c (p : ℝ) :
    (0 < p → HasTail (fun x => exp (-p*x)) 0 (1/p)) ∧
    (p ≤ 0 → Tendsto (area (fun x => exp (-p*x)) 0) atTop atTop) := by
  constructor
  · intro h
    have T := ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos h))).div_const (-p))
    have A := tail_by_primitive (f := fun x => exp (-p*x)) (a := 0) (by fun_prop)
      (by
        intro x _
        convert! (((hasDerivAt_id' x).const_mul (-p)).exp.div_const (-p)) using 1
        field_simp) T
    simpa [Function.comp_def] using A
  intro h
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop M] with x hx k
  have t := example_5_1_11 hx 1
  apply le_trans (b := area (fun _ => 1) 0 x) (by simpa [t.2] using k)
  exact t.1.mono (lemma_5_2_7 hx (by fun_prop)) (fun y hy =>
    one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr h) hy.1))
abbrev ExponentialTailCases := exercise_3_4_4_c -- 176:32-35

theorem exercise_3_4_5_a (n : ℕ) :
    HasTail (fun x => exp (-x)*x^n) 0 n.factorial := by
  induction n with
  | zero => simpa using (exercise_3_4_4_c 1).1 zero_lt_one
  | succ n ih =>
    have A (x : ℝ) (hx : 0 ≤ x) :
        area (fun t => exp (-t)*t^(n+1)) 0 x =
          -(x^(n+1)*exp (-x))+(n+1:ℝ)*area (fun t => exp (-t)*t^n) 0 x := by
      have w := theorem_3_3_15 (F := fun t => t^(n+1)) (G := fun t => -exp (-t))
        (f := fun t => (n+1:ℝ)*t^n) (g := fun t => exp (-t))
        (fun t _ => by simpa using! ((hasDerivAt_id' t).pow (n+1)).hasDerivWithinAt (s := Icc 0 x))
        (fun t _ => by simpa using! ((hasDerivAt_id' t).neg.exp.neg.hasDerivWithinAt (s := Icc 0 x)))
        (lemma_5_2_7 hx (by fun_prop)) (lemma_5_2_7 hx (by fun_prop))
      have S := (ih.1 x hx).scale (-(n+1:ℝ))
      rw [show (fun t : ℝ => t^(n+1)*exp (-t)) = (fun t => exp (-t)*t^(n+1)) from
        funext fun _ => mul_comm _ _,show (fun t : ℝ => -exp (-t)*((n+1:ℝ)*t^n)) =
          (fun t => -(n+1:ℝ)*(exp (-t)*t^n)) from funext fun _ => by ring,S.2] at w
      rw [w,zero_pow (Nat.succ_ne_zero n)]; ring
    refine ⟨fun _ e => lemma_5_2_7 e (by fun_prop),?_⟩
    have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).neg.add (ih.2.const_mul (n+1:ℝ))
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    simp only [neg_zero,zero_add] at t
    exact t.congr' ((eventually_ge_atTop 0).mono fun x hx => (A x hx).symm)
abbrev ExponentialMomentsByParts := exercise_3_4_5_a -- 176:44-50

theorem exercise_3_4_5_b : HasTail (fun x => exp (-x)*sin x) 0 (1/2) := by
  have L := ((Chapter02.damp tendsto_exp_neg_atTop_nhds_zero abs_sin_le_one).add
    (Chapter02.damp tendsto_exp_neg_atTop_nhds_zero abs_cos_le_one)).neg.div_const 2
  have w := tail_by_primitive (a := 0) (f := fun x => exp (-x)*sin x) (by fun_prop)
    (by
      intro x _
      have d := (hasDerivAt_id' x).neg.exp
      convert! (((d.mul (hasDerivAt_sin x)).add (d.mul (hasDerivAt_cos x))).neg.div_const 2)
        using 1
      simp only [Pi.neg_apply]; ring) L
  norm_num at w ⊢; exact w
abbrev DampedSineIntegral := exercise_3_4_5_b -- 176:51-54

theorem exercise_3_4_5_c :
    ¬ ∃ L, SplitLimit (fun x => x/(x^2+1)) univ atBot atTop 0 L := by
  rintro ⟨_,_,_,_,L,_,w,_⟩
  have T : Tendsto (fun x : ℝ => x^2+1) atTop atTop := by
    apply tendsto_atTop_mono (fun x => le_add_of_nonneg_right zero_le_one)
    exact tendsto_pow_atTop (by decide)
  apply not_tendsto_nhds_of_tendsto_atTop ((tendsto_log_atTop.comp T).atTop_div_const
    (by norm_num : (0:ℝ) < 2)) L
  apply w.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [primitive hx (by intro z hz; fun_prop (disch := positivity)) (F := fun t => log (t^2+1)/2)]
  · simp
  intro t _
  convert! ((((hasDerivAt_id' t).pow 2).add_const 1).log (show t^2+1 ≠ 0 by positivity)).div_const 2 using 1
  simp only [Pi.pow_apply]
  field_simp; ring
abbrev OddRationalFunctionFailsSeparateConvergence := exercise_3_4_5_c -- 176:55-59

theorem exercise_3_4_5_d : AtRight (fun x => x/√(1-x^2)) 0 1 1 := by
  have P {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have C : ContinuousOn (fun x => x/√(1-x^2)) (Ico (0:ℝ) 1) :=
    continuousOn_id.div (by fun_prop) fun _ hx => (sqrt_pos.mpr (P hx)).ne'
  have E := finiteEnd zero_lt_one
  have t : Tendsto (fun x : ℝ => 1-√(1-x^2)) (𝓝[<] 1) (𝓝 1) := by
    have u : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (((u.pow 2).const_sub 1).sqrt.const_sub 1)
  refine ⟨zero_lt_one,fun x hx => lemma_5_2_7 hx.1 (C.mono (E.segment.out E.start hx)),t.congr' ?_⟩
  filter_upwards [E.mem] with x hx
  rw [primitive hx.1 (C.mono (E.segment.out E.start hx)) (F := fun t => -√(1-t^2))]
  · simp; ring
  intro y hy
  have A := P (E.segment.out E.start hx hy)
  convert! ((((hasDerivAt_id' y).pow 2).const_sub 1).sqrt A.ne').neg using 1
  have b := sqrt_pos.mpr A
  simp only [Pi.pow_apply]
  field_simp; ring
abbrev CircularArcEndpoint := exercise_3_4_5_d -- 176:60-65

theorem exercise_3_4_5_e :
    AtLeft (fun x => cos x/x-sin x/x^2) 0 π (-1) := by
  have T : Tendsto (fun x => sin x/x) (𝓝[>] 0) (𝓝 1) := by
    have u := (Chapter02.theorem_2_1_6.mp
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin 0))).2
    rw [show slope sin 0 = fun x => (sin x-sin 0)/(x-0) from
      funext fun _ => slope_def_field ..] at u
    simpa using u
  have A := left_by_primitive pi_pos (f := fun x => cos x/x-sin x/x^2)
    (by intro x hx; have p := hx.1; fun_prop (disch := positivity)) (by
      intro x hx
      convert! (hasDerivAt_sin x).div (hasDerivAt_id' x) hx.1.ne' using 1
      field_simp [hx.1.ne']) T
  simpa using A
abbrev SineQuotientEndpoint := exercise_3_4_5_e -- 176:66-74

theorem exercise_3_4_5_f :
    HasTail (fun x => sin x/x+cos x/x^2) (π/2) 0 := by
  have T : Tendsto (fun x => -(cos x/x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_comm] using
      (Chapter02.damp tendsto_inv_atTop_zero abs_cos_le_one).neg
  have A := tail_by_primitive (a := π/2) (f := fun x => sin x/x+cos x/x^2)
    (by intro x hx; have p := (half_pos pi_pos).trans_le hx; fun_prop (disch := positivity))
    (by
      intro x hx
      have p := (half_pos pi_pos).trans_le hx
      convert! ((hasDerivAt_cos x).div (hasDerivAt_id' x) p.ne').neg using 1
      field_simp; ring) T
  simpa using A
abbrev CosineQuotientAtInfinity := exercise_3_4_5_f -- 176:75-83

end Trench.IntroductionToRealAnalysis.Chapter03
