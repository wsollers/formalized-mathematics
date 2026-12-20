import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Reproducing
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Rank
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Automorphisms
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Set Metric Complex Filter Function
open scoped InnerProductSpace ComplexConjugate Real Topology
variable {n : ℕ} {U V : Set (Space n)} {F G : Space n → Space n}
  {z w : Space n}

private lemma det_inv (o : IsOpen U) (v : IsOpen V) (h : definition_1_4_1 U V F G)
    (hz : z ∈ U) : p031_l21 G (F z) * p031_l21 F z = 1 := by
  have a := h.2.2.2.2.1
  have e : G ∘ F =ᶠ[𝓝 z] id := (eventually_mem_set.mpr (o.mem_nhds hz)).mono
    (fun _ hx => a hx)
  have t := ((map_iff v).mp h.2.1).comp ((map_iff o).mp h.1) h.2.2.1
  rw [p031_l21,p031_l21,← Matrix.det_mul,← proposition_1_3_6 o v h.1 h.2.1 h.2.2.1 hz,
    matrix_eq o ((map_iff o).mpr t) hz,e.fderiv_eq]
  simp

private lemma pull (o : IsOpen U) (v : IsOpen V) (h : definition_1_4_1 U V F G) (H : A V) :
    ∃ P : A U, ∀ x ∈ U, rep P x = p031_l21 F x * rep H (F x) := by
  obtain ⟨d,_,a,b,l,r⟩ := h
  have df := (map_iff o).mp d
  have dh := (joint o (p044_l05 o d)).mul ((rep_diff H).comp df a)
  have eq : F '' U = V := Subset.antisymm a.image_subset fun y hy => ⟨G y,b hy,r hy⟩
  have j (x) (hx : x ∈ U) : HasFDerivWithinAt F (p031_l10 F x) U x :=
    ((df.differentiableAt (o.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have k := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    o.measurableSet j l.injOn (fun y => ‖rep H y‖^2)).mp (by rw [eq]; exact (p160_l39 H).1)
  have m : MemLp (fun x => p031_l21 F x * rep H (F x)) 2 (bulk U) := by
    apply (memLp_two_iff_integrable_sq_norm
      (dh.continuousOn.aestronglyMeasurable o.measurableSet)).mpr
    apply k.congr_fun _ o.measurableSet
    intro x hx
    simp only [Pi.mul_apply,Function.comp_apply]
    rw [show (p031_l10 F x).det = ‖p031_l21 F x‖ ^ 2 from (proposition_1_3_7 o d hx).symm,abs_of_nonneg (sq_nonneg _),smul_eq_mul,norm_mul,mul_pow]
  exact ⟨embed dh m,fun _ hx => rep_embed o dh m hx⟩

theorem exercise_5_2_7 (o : IsOpen U) (v : IsOpen V) (h : definition_1_4_1 U V F G)
    (hz : z ∈ U) (hw : w ∈ U) :
    p162_l09 o z w = p031_l21 F z * conj (p031_l21 F w) * p162_l09 v (F z) (F w) := by
  obtain ⟨P,t⟩ := pull o v h (point v (F w))
  obtain ⟨d,e,a,b,l,r⟩ := h
  have rev : definition_1_4_1 V U G F := ⟨e,d,b,a,r,l⟩
  have eq : F '' U = V := Subset.antisymm a.image_subset fun y hy => ⟨G y,b hy,r hy⟩
  have det (x) (hx : x ∈ U) := det_inv o v (show definition_1_4_1 U V F G from
    ⟨d,e,a,b,l,r⟩) hx
  have j (x) (hx : x ∈ U) : HasFDerivWithinAt F (p031_l10 F x) U x :=
    ((((map_iff o).mp d).differentiableAt (o.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have test (H : A U) : ⟪P,H⟫_ℂ = p031_l21 G (F w) * rep H w := by
    obtain ⟨Q,u⟩ := pull v o rev H
    have val := equation_5_1 v (a hw) Q
    rw [u _ (a hw),l hw] at val
    rw [p160_l48,val]
    have i := integral_image_eq_integral_abs_det_fderiv_smul volume o.measurableSet
      j l.injOn (fun y => rep Q y * p162_l09 v (F w) y)
    rw [eq] at i
    rw [i]
    apply setIntegral_congr_fun o.measurableSet
    intro x hx
    simp only [Pi.mul_apply,Function.comp_apply]
    rw [show (p031_l10 F x).det = ‖p031_l21 F x‖ ^ 2 from (proposition_1_3_7 o d hx).symm,abs_of_nonneg (sq_nonneg _),Complex.real_smul,
      ← (Chapter00.p006_l28 _).1,u _ (a hx),l hx,t _ hx,p162_l12 v _ (a hx),map_mul]
    linear_combination -(rep H x * conj (p031_l21 F x) * conj (rep (point v (F w)) (F x))) *
      det x hx
  have id (H : A U) : ⟪point o w,H⟫_ℂ = ⟪conj (p031_l21 F w) • P,H⟫_ℂ := by
    erw [reproduces o hw,inner_smul_left P H (conj (p031_l21 F w)),starRingEnd_self_apply,test,← mul_assoc,
      mul_comm (p031_l21 F w),det w hw,one_mul]
  have ev : point o w = conj (p031_l21 F w) • P := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,id,sub_self]
  erw [p162_l09,ev,inner_smul_right (point o z) P (conj (p031_l21 F w)),reproduces o hz,t z hz,
    ← reproduces v (a hz),p162_l09]
  ring
abbrev BiholomorphicKernelLaw := @exercise_5_2_7

lemma polydisc_center (o : IsOpen (UnitPolydisc n)) (H : A (UnitPolydisc n)) :
    rep H 0 = (π^n)⁻¹ • ∫ x in UnitPolydisc n, rep H x := by
  let U := UnitPolydisc n
  have c := (p160_l39 H).1
  have m := (Lp.memLp H.val).ae_eq (rep_ae H).symm
  letI : IsFiniteMeasure (bulk U) := ⟨by simpa [bulk,U,UnitPolydisc,p013_l30] using
    (measure_ball_lt_top (μ := volume) (x := (0:Space n)) (r := 1))⟩
  have j : IntegrableOn (rep H) U := m.integrable (by norm_num)
  have lim : Tendsto (fun r : ℝ => ∫ x in ball (0:Space n) r, rep H x)
      (𝓝[<] 1) (𝓝 (∫ x in U, rep H x)) := by
    have t : Tendsto (fun r : ℝ => ∫ x in U, (ball (0:Space n) r).indicator (rep H) x)
        (𝓝[<] 1) (𝓝 (∫ x in U, rep H x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖rep H x‖)
        (Eventually.of_forall fun r => j.aestronglyMeasurable.indicator measurableSet_ball)
        (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) j.norm ?_
      · by_cases h : x ∈ ball (0:Space n) r <;> simp [h]
      filter_upwards [ae_restrict_mem o.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((eventually_gt_nhds (mem_ball.mp hx)).filter_mono
        nhdsWithin_le_nhds |>.mono fun r hr => (indicator_of_mem (mem_ball.mpr hr) _).symm)
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have s : ball (0:Space n) r ⊆ U := ball_subset_ball (show r < 1 from hr).le
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
      inter_eq_self_of_subset_left s]
  have scal : Tendsto (fun r : ℝ => (π^n * r^(2*n))⁻¹) (𝓝[<] 1) (𝓝 (π^n)⁻¹) := by
    simpa using (show ContinuousAt (fun r : ℝ => (π^n * r^(2*n))⁻¹) 1 by
      fun_prop (disch := positivity)).continuousWithinAt.tendsto (s := Iio 1)
  apply tendsto_nhds_unique tendsto_const_nhds ((scal.smul lim).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr p
  have a := exercise_1_2_10 (a := (0:Space n)) (r := ⟨fun _ => r,fun _ => p⟩) o
    (by rw [p013_l21 _ p]; exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr))
    (of_joint o (rep_diff H))
  rw [p013_l21 _ p,p161_l10 _ p] at a
  exact a.symm

theorem p164_l62_center (o : IsOpen (UnitPolydisc n)) (hz : z ∈ UnitPolydisc n) :
    p162_l09 o z 0 = (π:ℂ)⁻¹ ^ n := by
  have m : MemLp (fun _ : Space n => (π:ℂ)⁻¹ ^ n) 2 (bulk (UnitPolydisc n)) :=
    by
      haveI : IsFiniteMeasure (bulk (UnitPolydisc n)) := ⟨by
        simpa [bulk,UnitPolydisc,p013_l30] using
          (measure_ball_lt_top (μ := volume) (x := (0:Space n)) (r := 1))⟩
      exact memLp_const _
  let P := embed (differentiableOn_const _) m
  have id (H : A (UnitPolydisc n)) : ⟪point o 0,H⟫_ℂ = ⟪P,H⟫_ℂ := by
    rw [reproduces o (mem_ball_self zero_lt_one),polydisc_center o H,p160_l48,
      Complex.real_smul,← integral_const_mul]
    apply setIntegral_congr_fun o.measurableSet
    intro x hx
    dsimp only
    rw [show rep P x = _ from rep_embed o (differentiableOn_const _) m hx]
    simp [inv_pow,mul_comm]
  have e : point o 0 = P := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,id,sub_self]
  rw [p162_l09,e,reproduces o hz]
  exact rep_embed o (differentiableOn_const _) m hz
abbrev CenterPolydiscKernel := @p164_l62_center

def boxShift (w z : Space n) (i : Fin n) := p039_l44 (w i) (z i)

lemma shift_diff (hw : w ∈ UnitPolydisc n) (hz : z ∈ UnitPolydisc n) (i : Fin n) :
    HasDerivAt (p039_l44 (w i))
      ((conj (w i) * w i - 1) / (1-conj (w i)*z i)^2) (z i) := by
  have a := (disc_shift (p013_l32.mp hw i) (p013_l32.mp hz i)).1
  convert! ((hasDerivAt_id' (z i)).const_sub (w i)).fun_div
    (((hasDerivAt_id' (z i)).const_mul (conj (w i))).const_sub 1) a using 1
  ring

lemma shift_biholo (hw : w ∈ UnitPolydisc n) :
    definition_1_4_1 (UnitPolydisc n) (UnitPolydisc n) (boxShift w) (boxShift w) := by
  have d : DifferentiableOn ℂ (boxShift w) (UnitPolydisc n) := by
    intro z hz
    exact (differentiableAt_pi.mpr fun i => (shift_diff hw hz i).differentiableAt.comp z
      (differentiableAt_apply i z)).differentiableWithinAt
  have a := (map_iff isOpen_ball).mpr d
  have t : MapsTo (boxShift w) (UnitPolydisc n) (UnitPolydisc n) :=
    fun z hz => p013_l32.mpr fun i => (disc_shift (p013_l32.mp hw i) (p013_l32.mp hz i)).2.1
  have e : LeftInvOn (boxShift w) (boxShift w) (UnitPolydisc n) :=
    fun z hz => funext fun i => (disc_shift (p013_l32.mp hw i) (p013_l32.mp hz i)).2.2
  exact ⟨a,a,t,t,e,e⟩

lemma shift_jac (hw : w ∈ UnitPolydisc n) (hz : z ∈ UnitPolydisc n) :
    p031_l21 (boxShift w) z = ∏ i, (conj (w i) * w i - 1) / (1-conj (w i)*z i)^2 := by
  let d (i : Fin n) := (conj (w i) * w i - 1) / (1-conj (w i)*z i)^2
  have a := (shift_biholo hw).1
  have m : p030_l63 (boxShift w) z = Matrix.diagonal d := by
    rw [matrix_eq isOpen_ball a hz]
    ext i j
    let P : Space n →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have c := (((map_iff isOpen_ball).mp a).differentiableAt (isOpen_ball.mem_nhds hz))
    have k := (shift_diff hw hz i).hasFDerivAt.comp z P.hasFDerivAt
    have e := (P.hasFDerivAt.comp z c.hasFDerivAt).unique k
    have b := DFunLike.congr_fun e (Pi.single j (1:ℂ))
    by_cases t : i = j <;> simpa [LinearMap.toMatrix'_apply,P,d,Pi.single_apply,
      Matrix.diagonal_apply,t] using b
  rw [p031_l21,m,Matrix.det_diagonal]

theorem exercise_5_2_8 (hz : z ∈ UnitPolydisc n) (hw : w ∈ UnitPolydisc n) :
    p162_l09 (U := UnitPolydisc n) isOpen_ball z w =
      (1 / (π:ℂ)^n) * ∏ i, 1 / (1-z i*conj (w i))^2 := by
  have h := shift_biholo hw
  have t : boxShift w w = 0 := by ext i; simp [boxShift,p039_l44]
  rw [exercise_5_2_7 isOpen_ball isOpen_ball h hz hw,t,
    p164_l62_center isOpen_ball (h.2.2.1 hz),shift_jac hw hz,shift_jac hw hw,
    map_prod,← Finset.prod_mul_distrib,mul_comm _ ((π:ℂ)⁻¹^n),inv_pow,one_div]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have a := (disc_shift (p013_l32.mp hw i) (p013_l32.mp hw i)).1
  simp only [map_div₀,map_sub,map_one,map_mul,starRingEnd_self_apply,map_pow]
  rw [mul_comm (w i) (conj (w i)),mul_comm (z i) (conj (w i))]
  field_simp [a,(disc_shift (p013_l32.mp hw i) (p013_l32.mp hz i)).1]
  ring
abbrev PolydiscProductKernel := @exercise_5_2_8

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
