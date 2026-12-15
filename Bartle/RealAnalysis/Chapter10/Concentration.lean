import Bartle.RealAnalysis.Chapter10.Fractions
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Chapter08 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {L : ℝ} {u : ℕ → ℝ → ℝ}

abbrev zeroLimit (u : ℕ → ℝ → ℝ) := Pointwise u (fun _ => 0) (Icc 0 1)
abbrev dominatedFamily (u : ℕ → ℝ → ℝ) := ∃ g, G g 0 1 ∧ ∀ n, ∀ᵐ x ∂localVol 0 1, |u (n+1) x| ≤ g x

theorem failsDomination (H : Areas u 0 1 L) (i : L ≠ 0)
    (T : ∀ᵐ x ∂localVol 0 1, Tendsto (fun n => u n x) atTop (𝓝 0)) : ¬ dominatedFamily u := by
  rintro ⟨g,h,k⟩; have F := (finiteValue zero_lt_one).mpr (h.val zero_le_one)
  have shift := tendsto_add_atTop_nat 1
  obtain ⟨_,Y,W⟩ := theorem_10_4_5 (I := closed 0 1 zero_lt_one) (u := fun n => u (n+1)) (f := fun _ => 0)
    (v := fun n => GI (u (n+1)) 0 1) (fun n => (finiteValue zero_lt_one).mpr ((H.1 (n+1)).val zero_le_one))
    (T.mono fun _ j => j.comp shift)
    (F.scale (-1)) F (fun n => (k n).mono fun x j => by simpa using abs_le.mp j)
  have P : HasG (fun _ => 0) 0 1 0 := by simpa using constG 0 0 1
  exact i ((tendsto_nhds_unique (H.2.comp shift) W).trans (Y.unique ((finiteValue zero_lt_one).mpr P)))

theorem spikeFacts (H : Areas u 0 1 L) (i : L ≠ 0) (T : zeroLimit u) :
    ¬ dominatedFamily u ∧ (¬ ∃ M, ControlsAbs u (fun _ => M) 0 1) ∧ ¬ UniformLimit u (fun _ => 0) (Icc 0 1) := by
  have K := failsDomination H i ((ae_restrict_mem measurableSet_Icc).mono T)
  refine ⟨K,fun ⟨M,bound⟩ => K ⟨_,⟨_,constG M 0 1⟩,fun n => (ae_restrict_mem measurableSet_Icc).mono (bound (n+1))⟩,fun V => ?_⟩
  have P := tendsto_nhds_unique H.2 (theorem_10_4_1 zero_lt_one H.1 V).2
  exact i (by simpa [(constG 0 0 1).val zero_le_one] using P)

theorem exercise_10_4_3_a : Pointwise (zoom damping) origin (Icc 0 1) ∧ ¬ UniformLimit (zoom damping) origin (Icc 0 1) ∧
    ControlsAbs (zoom damping) (fun _ => 1) 0 1 ∧ Falling (zoom damping) 0 1 ∧ Areas (zoom damping) 0 1 0 := by
  have B : ControlsAbs (zoom damping) (fun _ => 1) 0 1 := by
    intro n x i; rw [zoom,damping,abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) i.1))
  refine ⟨fun _ i => exercise_8_1_7 _ i.1,?_,B,?_,?_⟩
  · apply moving (exp_pos (-1)) (fun n => 1/n); intro n h; have j : (1:ℝ) ≤ n := by exact_mod_cast h
    have w : 0 < 1/(n:ℝ) := by positivity
    exact ⟨⟨w.le,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩,by
      have hn : n ≠ 0 := by omega
      simp [zoom,damping,origin,hn,w.ne',(by omega : n ≠ 0),mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),abs_of_pos (exp_pos _)] <;> simp [hn,abs_of_pos (exp_pos _)]⟩
  · intro x i n m j; exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) i.1))
  simpa using constAreas zero_lt_one (L := 0) (fun n => by unfold zoom damping; fun_prop) B
    (fun x i => by simpa [origin,i.1.ne'] using exercise_8_1_7 x i.1.le)

abbrev pole (n : ℕ) (x : ℝ) := exp (-(n*x))/x

theorem exercise_10_4_3_b : zeroLimit pole ∧ Falling pole 0 1 ∧ (∀ n, ¬ G (pole n) 0 1) ∧
    ¬ UniformLimit pole (fun _ => 0) (Icc 0 1) ∧ (¬ ∃ M, ControlsAbs pole (fun _ => M) 0 1) ∧
    ¬ dominatedFamily pole := by
  have D (n : ℕ) (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : 1/x ≤ exp n*pole n x := by
    rw [pole,← mul_div_assoc,← exp_add]; exact div_le_div_of_nonneg_right (one_le_exp_iff.mpr (by
      nlinarith [Nat.cast_nonneg (α := ℝ) n,i.2])) i.1
  have V (n : ℕ) (i : 1 ≤ n) : 1/(n:ℝ) ∈ Icc (0:ℝ) 1 ∧ pole n (1/n) = exp (-1)*n := by
    have w : (1:ℝ) ≤ n := by exact_mod_cast i
    have z : (0:ℝ) < n := by linarith
    exact ⟨⟨by positivity,(div_le_iff₀ z).mpr (by simpa using w)⟩,by simp [pole,mul_div_cancel₀ _ z.ne',div_eq_mul_inv,z.ne']⟩
  refine ⟨fun x i => ?_,fun x i n m j => ?_,fun n h => noReciprocalBound (h.scale (exp n)) (D n),?_,?_,?_⟩
  · change Tendsto (fun n => pole n x) atTop (𝓝 0)
    by_cases e : x = 0 <;> simpa [e,origin,pole,zoom,damping,Chapter03.Lim,p239_l35] using (exercise_8_1_7 x i.1).div_const x
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) i.1))) i.1
  · apply moving (exp_pos (-1)) (fun n => 1/n); intro n i
    refine ⟨(V n i).1,?_⟩; rw [(V n i).2,sub_zero,abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (exp_pos _).le (by exact_mod_cast i)
  · rintro ⟨M,H⟩; obtain ⟨n,k⟩ := exists_nat_gt (max 1 (M/exp (-1)))
    have p : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans k.le
    have Q := H n _ (V n p).1; rw [(V n p).2] at Q
    linarith [le_abs_self (exp (-1)*n),(div_lt_iff₀ (exp_pos _)).mp ((le_max_right _ _).trans_lt k)]
  rintro ⟨g,H,B⟩
  have P := ((finiteValue zero_lt_one).mpr (H.val zero_le_one)).positive ((B 0).mono fun _ j => (abs_nonneg _).trans j)
  have Q : Integrable (pole 1) (localVol 0 1) :=
    P.mono' (Measurable.aestronglyMeasurable (by unfold pole; fun_prop)) ((B 0).mono fun x j => by rw [Real.norm_eq_abs]; exact j)
  have K : G (pole 1) 0 1 := ⟨_,fromBochner zero_lt_one Q⟩
  exact noReciprocalBound (K.scale (exp 1)) (by simpa using D 1)

abbrev peak (n : ℕ) (x : ℝ) := n*x*exp (-(n*x))
abbrev heavy (n : ℕ) (x : ℝ) := (n:ℝ)^2*x*exp (-(n*x))
abbrev narrow (n : ℕ) (x : ℝ) := n*x*exp (-((n:ℝ)^2*x^2))
abbrev hot (n : ℕ) (x : ℝ) := n*x*exp (-(n*x^2))

theorem notDirectional (T : zeroLimit u) (i : 0 < u 1 (1/8)) (j : u 1 (1/8) < u 2 (1/8)) :
    ¬ SequenceMono u (Icc 0 1) := by
  have m : (1/8:ℝ) ∈ Icc 0 1 := by norm_num
  rintro (h|h)
  · exact i.not_ge (ge_of_tendsto (T _ m) ((eventually_ge_atTop 1).mono fun _ k => h _ m k))
  exact j.not_ge (h _ m (by decide : 1 ≤ (2:ℕ)))

theorem smallRise {a b : ℝ} (h : b-a ≤ 1/2) : exp (-a) < 2*exp (-b) := by
  have E : exp (1/2) < 2 := by
    have H : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
    nlinarith [exp_one_lt_three]
  rw [show -a = (b-a)+ -b by ring,exp_add]; exact mul_lt_mul_of_pos_right ((exp_le_exp.mpr h).trans_lt E) (exp_pos _)

theorem movingProfile (E : ∀ n ≥ 1, u n (1/n) = exp (-1)) : ¬ UniformLimit u (fun _ => 0) (Icc 0 1) := by
  apply moving (exp_pos (-1)) (fun n => 1/n); intro n i; have j : (1:ℝ) ≤ n := by exact_mod_cast i
  exact ⟨⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩,by change _ ≤ |u n (1/(n:ℝ)) - 0|; rw [E n i,sub_zero,abs_of_pos (exp_pos _)]⟩

theorem peakBound (x : ℝ) (i : 0 ≤ x) : x*exp (-x) ≤ 1/exp 1 := by
  rw [le_div_iff₀ (exp_pos _),mul_assoc,← exp_add,show -x+1 = -(x-1) by ring,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (x-1)]

theorem exercise_10_4_3_c : zeroLimit peak ∧ ¬ UniformLimit peak (fun _ => 0) (Icc 0 1) ∧
    ControlsAbs peak (fun _ => 1/exp 1) 0 1 ∧ ¬ SequenceMono peak (Icc 0 1) ∧ Areas peak 0 1 0 := by
  have T : zeroLimit peak := by
    intro x i; rcases i.1.eq_or_lt with rfl|j
    · change Tendsto (fun n => peak n 0) atTop (𝓝 0); simp [peak]
    simpa [peak,Chapter03.Lim,Function.comp_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (dilate j)
  have B : ControlsAbs peak (fun _ => 1/exp 1) 0 1 := by
    intro n x j; have := j.1; rw [peak,abs_of_nonneg (by positivity)]; exact peakBound _ (by positivity)
  refine ⟨T,movingProfile (by intro n i; simp [peak,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]),B,
    notDirectional T (by unfold peak; positivity) ?_,?_⟩
  · have H := smallRise (a := 1/8) (b := 2/8) (by norm_num); norm_num [peak] at *; linarith
  simpa using constAreas zero_lt_one (L := 0) (fun n => by unfold peak; fun_prop) B (fun _ i => T _ (Ioo_subset_Icc_self i))

theorem heavyArea (n : ℕ) : HasG (heavy n) 0 1 (1-((n:ℝ)+1)*exp (-(n:ℝ))) := by
  let F x := -((n:ℝ)*x+1)*exp (-(n*x))
  convert interiorFTC zero_lt_one (F := F) (f := heavy n) (by unfold F; fun_prop) (by
    intro x _; have D := (hasDerivAt_id' x).const_mul (n:ℝ)
    convert! (D.add_const 1).neg.mul D.neg.exp using 1; unfold heavy; simp only [Pi.neg_apply]; ring) using 1
  simp [F]; ring

theorem exercise_10_4_3_d : zeroLimit heavy ∧ ¬ UniformLimit heavy (fun _ => 0) (Icc 0 1) ∧
    (¬ ∃ M, ControlsAbs heavy (fun _ => M) 0 1) ∧ ¬ dominatedFamily heavy ∧
    ¬ SequenceMono heavy (Icc 0 1) ∧ Areas heavy 0 1 1 := by
  have T : zeroLimit heavy := by
    intro x i; rcases i.1.eq_or_lt with rfl|j
    · change Tendsto (fun n => heavy n 0) atTop (𝓝 0); simp [heavy]
    have Z := (exercise_8_1_9_b x i.1).div_const x; rw [zero_div] at Z
    apply Z.congr; intro n; unfold zoom pulse heavy; field_simp <;> ring
  have H : Areas heavy 0 1 1 := by
    refine ⟨fun n => ⟨_,heavyArea n⟩,?_⟩
    have M := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have N := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def,add_mul,fun n => (heavyArea n).val zero_le_one] using (M.add N).const_sub 1
  obtain ⟨B,N,U⟩ := spikeFacts H one_ne_zero T
  refine ⟨T,U,N,B,notDirectional T (by unfold heavy; positivity) ?_,H⟩
  have Z := smallRise (a := 1/8) (b := 2/8) (by norm_num); norm_num [heavy] at *; linarith [exp_pos (-(1/4))]

theorem exercise_10_4_3_e : zeroLimit narrow ∧ ¬ UniformLimit narrow (fun _ => 0) (Icc 0 1) ∧
    ControlsAbs narrow (fun _ => 1/√(2*exp 1)) 0 1 ∧ ¬ SequenceMono narrow (Icc 0 1) ∧ Areas narrow 0 1 0 := by
  have T : zeroLimit narrow := by
    intro x i; rcases i.1.eq_or_lt with rfl|j
    · change Tendsto (fun n => narrow n 0) atTop (𝓝 0); simp [narrow]
    have W := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp (dilate j))
    apply squeeze_zero_norm' _ W; filter_upwards [(dilate j).eventually (eventually_ge_atTop 1)] with n m
    simp only [p239_l35,narrow,Real.norm_eq_abs,Function.comp_apply,pow_one,← mul_pow,abs_of_nonneg (show 0 ≤ n*x*exp (-((n*x)^2)) by positivity)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    change 1 ≤ (n:ℝ)*x at m; nlinarith [sq_nonneg ((n:ℝ)*x - 1)]
  have B : ControlsAbs narrow (fun _ => 1/√(2*exp 1)) 0 1 := by
    intro n x i; apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,narrow,← mul_pow,mul_pow (↑n*x) _ 2,div_pow,sq_sqrt (by positivity),one_pow,sq (exp _),← exp_add]
    have W := peakBound (2*(n*x)^2) (by positivity); rw [show -((n*x)^2)+ -((n*x)^2) = -(2*(n*x)^2) by ring]
    field_simp at W ⊢; nlinarith
  refine ⟨T,movingProfile (by intro n i; rw [narrow,← mul_pow,mul_div_cancel₀ _ (by positivity)]; simp),B,
    notDirectional T (by unfold narrow; positivity) ?_,?_⟩
  · have H := smallRise (a := 1/64) (b := 1/16) (by norm_num); norm_num [narrow] at *; linarith
  simpa using constAreas zero_lt_one (L := 0) (fun n => by unfold narrow; fun_prop) B (fun _ i => T _ (Ioo_subset_Icc_self i))

theorem exercise_10_4_3_f : zeroLimit hot ∧ ¬ UniformLimit hot (fun _ => 0) (Icc 0 1) ∧
    (¬ ∃ M, ControlsAbs hot (fun _ => M) 0 1) ∧ ¬ dominatedFamily hot ∧
    ¬ SequenceMono hot (Icc 0 1) ∧ Areas hot 0 1 (1/2) := by
  have E (n : ℕ) (x : ℝ) : hot n x = (1/2)*heat n x := by unfold hot heat; ring
  obtain ⟨K,P,V,_⟩ := example_8_2_1_d
  have T : zeroLimit hot := fun x i => by change Tendsto (fun n => hot n x) atTop (𝓝 0); simpa [p239_l35,E,one_div] using (P x i).const_mul (2:ℝ)⁻¹
  have A n := ((ofR zero_lt_one ⟨_,K n⟩).scale (1/2)).congr (g := hot n) (fun _ _ => (E ..).symm)
  have H : Areas hot 0 1 (1/2) := ⟨fun n => ⟨_,A n⟩,by simpa using (V.const_mul (1/2)).congr (fun n => ((A n).val zero_le_one).symm)⟩
  obtain ⟨B,N,U⟩ := spikeFacts H (by norm_num) T
  refine ⟨T,U,N,B,notDirectional T (by unfold hot; positivity) ?_,H⟩
  have Z := smallRise (a := 1/64) (b := 1/32) (by norm_num); norm_num [hot] at *; linarith

abbrev ExponentialOriginSpike := @exercise_10_4_3_a
abbrev ExponentialPoleFailure := @exercise_10_4_3_b
abbrev ConstantExponentialPeak := @exercise_10_4_3_c
abbrev ConcentratingExponentialMass := @exercise_10_4_3_d
abbrev NarrowGaussianPeak := @exercise_10_4_3_e
abbrev HalfHeatMass := @exercise_10_4_3_f

end
end Bartle.RealAnalysis.Chapter10
