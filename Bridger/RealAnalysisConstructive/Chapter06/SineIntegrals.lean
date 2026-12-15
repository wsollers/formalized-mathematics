import Bridger.RealAnalysisConstructive.Chapter06.Laplace

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Real Set Filter Topology Chapter04 Chapter05
variable {x t M : ℝ}

abbrev p234_l35 := @exercise_5_3_14_b

lemma finiteExp (p : 0 < M) (o : 0 ≤ x) :
    area (fun t => exp (-M*t)) 0 x = (1-exp (-M*x))/M := by
  have D : UD (fun t => exp (-M*t)/ -M) (fun t => exp (-M*t)) (Icc 0 x) := by
    apply compactD _ (by fun_prop)
    intro t _
    apply (((hasDerivAt_id' t).const_mul (-M)).exp.div_const (-M)).congr_deriv
    field_simp
  rw [corollary_6_3_6 ordConnected_Icc D (left_mem_Icc.mpr o) (right_mem_Icc.mpr o),mul_zero,exp_zero]
  ring

lemma expError (p : 0 < M) (f g : ℝ → ℝ) (u : ContinuousOn f (Icc 0 M))
    (v : ContinuousOn g (Icc 0 M)) (k : ∀ x ∈ Icc 0 M, |f x-g x| ≤ exp (-M*x)) :
    |area f 0 M-area g 0 M| ≤ 1/M := by
  rw [← areaSub p.le u v]
  exact ((areaAbs p.le (u.sub v)).trans (areaMono p.le (u.sub v).abs
    (show ContinuousOn (fun x => exp (-M*x)) _ by fun_prop) k)).trans
      (by rw [finiteExp p p.le]; exact div_le_div_of_nonneg_right (by linarith [exp_pos (-M*M)]) p.le)

theorem p234_l46 (p : 0 < M) : |area sinc 0 M-arctan M| ≤ 3/M := by
  let H := fun x t => damp x 1 t
  have U : Joint H (Icc 0 M) (Icc 0 M) := jointCompact (by unfold H damp; fun_prop)
  have J := corollary_6_5_13 p.le p.le U
  have A := expError p sinc (p230_l25 (fun t x => H x t) 0 M) continuous_sinc.continuousOn
    (ucCont (proposition_6_5_10 p.le (swapJoint U))) (by
      intro t i
      unfold p230_l25 H damp
      rcases i.1.eq_or_lt with rfl|q
      · simp [areaConst]
      · dsimp only
        rw [show (fun x => exp (-x*t)*sin (1*t)) = (fun x => sin t*exp (-t*x)) by
            ext; rw [one_mul,mul_comm]; ring_nf,
          areaScale p.le (by fun_prop),finiteExp q p.le,
          show sinc t-sin t*((1-exp (-t*M))/t) = sinc t*exp (-M*t) by
            rw [sinc_of_ne_zero q.ne',show -t*M = -M*t by ring]; ring,
          abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (exp_pos _).le (abs_sinc_le_one t))
  have C := ucCont (proposition_6_5_10 p.le U)
  let V := fun x : ℝ => 1/(1+x^2)
  have D : ContinuousOn V (Icc 0 M) := by unfold V; fun_prop (disch := intros; positivity)
  have B := expError p (fun x => (1/2)*p230_l25 H 0 M x) (fun x => (1/2)*V x)
    (continuousOn_const.mul C) (continuousOn_const.mul D) (by
      intro x i
      obtain ⟨l,r⟩ := p236_l29 x 1 p.le
      have Y : (1+x^2)*area (damp x 1) 0 M =
          1-dampCos x 1 M-x*damp x 1 M := by linear_combination -r-x*l
      unfold p230_l25 H V
      rw [show 1/2*area (damp x 1) 0 M-1/2*(1/(1+x^2)) =
          (-dampCos x 1 M-x*damp x 1 M)/(2*(1+x^2)) by
            field_simp; linarith,abs_div,abs_of_pos (by positivity : 0 < 2*(1+x^2)),div_le_iff₀ (by positivity)]
      have h := i.1
      refine (abs_sub _ _).trans ?_
      unfold dampCos damp
      rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg h,
        show -x*M = -M*x by ring]
      have P := exp_pos (-M*x)
      nlinarith [mul_le_of_le_one_right P.le (abs_cos_le_one (1*M)),
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right P.le (abs_sin_le_one (1*M))) h,
        mul_nonneg (sq_nonneg (x-1)) P.le])
  rw [areaScale p.le C,areaScale p.le D] at B
  unfold p230_l25 at A B
  rw [J] at A
  rw [example_6_5_7_atan]
  unfold V at B
  rw [show 3/M = 3*(1/M) by ring]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp A).1,(abs_le.mp B).1],
    by linarith [(abs_le.mp A).2,(abs_le.mp B).2]⟩

theorem p234_l43 : Upper sinc 0 (π/2) := by
  have L : Tendsto (fun M => area sinc 0 M-arctan M) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop 0).mono fun M p => by rw [Real.norm_eq_abs]; exact p234_l46 p)
      (tendsto_const_nhds.div_atTop tendsto_id)
  simpa using L.add (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

def exercise_6_5_13 (x : ℝ) := sin (π*x)/log x
abbrev spil := exercise_6_5_13

theorem exercise_6_5_13_a : ContinuousOn spil (Ioo 0 1) ∧ Tendsto spil (𝓝[>] 0) (𝓝 0) ∧
    Tendsto spil (𝓝[≠] 1) (𝓝 (-π)) := by
  refine ⟨ContinuousOn.div (by fun_prop) (continuousOn_id.log (fun _ i => i.1.ne'))
    (fun _ i => log_ne_zero_of_pos_of_ne_one i.1 i.2.ne),?_,?_⟩
  · exact ((show Continuous (fun x : ℝ => sin (π*x)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto.div_atBot tendsto_log_nhdsGT_zero
  · have W : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)
    have N : Tendsto (fun x : ℝ => sin (π*x)) (𝓝[≠] 1) (𝓝 0) := by
      simpa using (show Continuous (fun x : ℝ => sin (π*x)) by fun_prop).continuousWithinAt
        (x := 1) (s := {1}ᶜ) |>.tendsto
    have K := (continuousAt_log one_ne_zero).continuousWithinAt (s := {1}ᶜ)
    refine HasDerivAt.lhopital_zero_nhdsNE
      (Eventually.of_forall fun x => ((hasDerivAt_id' x).const_mul π).sin)
      (W.mono fun x i => hasDerivAt_log i.ne') (W.mono fun x i => by positivity)
      N (by simpa using K.tendsto) ?_
    have H : ContinuousAt (fun x : ℝ => cos (π*x)*(π*1)/x⁻¹) 1 := by fun_prop (disch := norm_num)
    simpa using H.continuousWithinAt (s := {1}ᶜ) |>.tendsto

def p238_l29 (x : ℝ) := if x = 1 then -π else spil x

theorem exercise_6_5_13_b : LocalUC p238_l29 (Ici 0) ∧ UC p238_l29 (Icc 0 1) ∧
    EqOn p238_l29 spil (Ioo 0 1) := by
  have C : ContinuousOn p238_l29 (Ici 0) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_iff_punctured_nhds.mpr
    by_cases i : x = 1
    · subst x
      rw [show p238_l29 1 = -π by simp [p238_l29]]
      exact exercise_6_5_13_a.2.2.congr' (eventually_mem_nhdsWithin.mono fun y h =>
        (if_neg (show y ≠ 1 from h)).symm)
    · by_cases j : x = 0
      · subst x
        have t := ((show Continuous (fun x : ℝ => sin (π*x)) by fun_prop).continuousWithinAt
          (x := 0) (s := {0}ᶜ)).tendsto.div_atBot tendsto_log_nhdsNE_zero
        rw [show p238_l29 0 = 0 by simp [p238_l29,spil,exercise_6_5_13]]
        apply t.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with y k
        exact (if_neg k.ne).symm
      · have D : ContinuousAt spil x :=
          ContinuousAt.div (by fun_prop) (continuousAt_log j)
            (log_ne_zero_of_pos_of_ne_one ((mem_Ici.mp hx).lt_of_ne (Ne.symm j)) i)
        rw [show p238_l29 x = spil x by simp [p238_l29,i]]
        apply (D.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds i)] with y t
        exact (if_neg (show y ≠ 1 from t)).symm
  exact ⟨localOfCont ordConnected_Ici C,contUC (C.mono Icc_subset_Ici_self),
    fun _ i => if_neg i.2.ne⟩

lemma sinePrimitive (i : 2 ≤ x) :
    area (fun t => sin (π*t)) 2 x = -cos (π*x)/π- -cos (π*2)/π := by
  have D : UD (fun t => -cos (π*t)/π) (fun t => sin (π*t)) (Icc 2 x) := by
    apply compactD _ (by fun_prop)
    intro t _
    apply ((((hasDerivAt_id' t).const_mul π).cos).neg.div_const π).congr_deriv
    have := pi_pos; field_simp <;> ring
  exact corollary_6_3_6 ordConnected_Icc D (left_mem_Icc.mpr i) (right_mem_Icc.mpr i)

theorem exercise_6_5_13_c : AtRight p238_l29 0 := by
  have A : AntitoneOn (fun t => (log t)⁻¹) (Ici 2) := by
    intro x i y _ o
    exact inv_anti₀ (log_pos (one_lt_two.trans_le i)) (log_le_log (by linarith [mem_Ici.mp i]) o)
  have V := localOfCont ordConnected_Ici
    (show ContinuousOn (fun t => sin (π*t)) (Ici 2) by fun_prop)
  have K (t : ℝ) (j : 2 ≤ t) : |area (fun z => sin (π*z)) 2 t| < 3/π := by
    rw [sinePrimitive j,← sub_div,abs_div,abs_of_pos pi_pos]
    exact (div_lt_div_iff_of_pos_right pi_pos).mpr (by
      linarith [abs_sub (-cos (π*t)) (-cos (π*2)),abs_neg (cos (π*t)),abs_neg (cos (π*2)),
        abs_cos_le_one (π*t),abs_cos_le_one (π*2)])
  obtain ⟨L,H⟩ := exercise_6_5_12 A (fun _ i => (inv_pos.mpr (log_pos (one_lt_two.trans_le i))).le)
    tendsto_log_atTop.inv_tendsto_atTop V K
  apply (lemma_5_3_12 exercise_6_5_13_b.1 (show (0:ℝ) ≤ 2 by norm_num)).1.mp
  refine ⟨L,H.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with y o
  rw [areaEq o (ucCont (exercise_6_5_13_b.1 (by norm_num) (mem_Ici.mpr (by linarith))))]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le o]
  intro t i
  simp [p238_l29,spil,exercise_6_5_13,show t ≠ 1 by linarith [i.1],div_eq_mul_inv,mul_comm]

theorem exercise_6_5_13_c_abs : Tendsto (area (fun t => |p238_l29 t|) 0) atTop atTop := by
  let g := fun t => |sineRatio t|
  let f := fun t => |p238_l29 t|
  have U := localAbs exercise_6_5_13_b.1
  have V : LocalUC g (Ici 1) := fun _ i _ _ => contUC (ucCont (p200_l56 (fun r =>
    not_lt_of_ge r.1 (zero_lt_one.trans_le i)))).abs
  have p : (1:ℝ) ≤ π*2 := by linarith [pi_gt_three]
  have L : Tendsto (fun y => area g 1 (π*y)-area g 1 (π*2)) atTop atTop := by
    simpa only [sub_eq_add_neg,Function.comp_def,id_eq,g] using tendsto_atTop_add_const_right
      atTop (-area g 1 (π*2)) (exercise_5_3_16_b.comp (tendsto_id.const_mul_atTop pi_pos))
  refine tendsto_atTop_mono' atTop ?_ L
  filter_upwards [eventually_ge_atTop (2:ℝ)] with y o
  have O := mul_le_mul_of_nonneg_left o pi_pos.le
  have B := proposition_6_5_1 ordConnected_Icc (Subset.refl _) o (V p (p.trans O))
    (restrictD (exercise_6_1_1_b π) (subset_univ _))
    (fun t i => ⟨mul_le_mul_of_nonneg_left i.1 pi_pos.le,mul_le_mul_of_nonneg_left i.2 pi_pos.le⟩)
  rw [← localCut ordConnected_Ici V (mem_Ici.mpr le_rfl) (p.trans O) p,add_sub_cancel_left,← B,
    ← localCut ordConnected_Ici U (mem_Ici.mpr le_rfl) (show 0 ≤ y by linarith) (show (0:ℝ) ≤ 2 by norm_num)]
  apply le_add_of_nonneg_of_le (areaNonneg (by norm_num) (ucCont (U (mem_Ici.mpr le_rfl) (by norm_num))) (fun _ _ => abs_nonneg _))
  refine areaMono o ((ucCont (V p (p.trans O))).comp (by fun_prop) (fun t i =>
    ⟨mul_le_mul_of_nonneg_left i.1 pi_pos.le,mul_le_mul_of_nonneg_left i.2 pi_pos.le⟩) |>.mul continuousOn_const)
    (ucCont (U (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)))) ?_
  intro t i
  have q : 1 < t := by linarith [i.1]
  have r := zero_lt_one.trans q
  simp only [g,sineRatio,p238_l29,if_neg q.ne',spil,exercise_6_5_13,abs_div,
    abs_of_pos (log_pos q),abs_of_pos (mul_pos pi_pos r)]
  rw [show |sin (π*t)|/(π*t)*π = |sin (π*t)|/t by have := pi_pos; field_simp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (log_pos q) (by linarith [log_le_sub_one_of_pos r])

abbrev FilledSinc := @p234_l35
abbrev SincRectangle := @p234_l46
abbrev DirichletIntegral := @p234_l43
abbrev SinePiLog := @exercise_6_5_13
abbrev SinePiLogLimits := @exercise_6_5_13_a
abbrev ProperSinePiLog := @p238_l29
abbrev SinePiLogExtension := @exercise_6_5_13_b
abbrev SinePiLogConditional := @exercise_6_5_13_c
abbrev SinePiLogAbsoluteDivergence := @exercise_6_5_13_c_abs

end
end Bridger.RealAnalysisConstructive.Chapter06
