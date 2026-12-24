import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Boundary
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Transform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Theorem 0.1.1. Cauchy's integral formula on a Jordan domain

Lebl refers to Green's theorem on page 9. The compact plane formula in
Chapter 4 gives Green's identity by integration along the boundary.
The cutoff estimates below pass to continuous boundary values without
assuming a derivative there. The index argument uses the convention
for positive orientation in Appendix B.
-/

open Set Function Complex Filter Metric MeasureTheory
open scoped Topology Real Interval

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open AppendixB Chapter04
namespace JordanGreen

variable (P : RegularPath) {g f : ℂ → ℂ}

private def kernel (g : ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  g z * ((P.γ t - z)⁻¹ * deriv P.γ t)

-- Even when the pole is on the path, the planar integral of its
-- absolute value is uniformly bounded on a fixed bounded set.
private lemma integrableKernel (continuousData : Continuous g)
    (compactData : HasCompactSupport g) :
    Integrable (uncurry (kernel P g))
      ((volume.restrict (Ioc P.a P.b)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Ioc P.a P.b)
  obtain ⟨R,_,outside⟩ := cutoff_bound compactData
  obtain ⟨M,bound⟩ := compactData.exists_bound_of_continuous continuousData
  obtain ⟨L,pathBound⟩ := isCompact_Icc.exists_bound_of_continuousOn P.cont
  let weight := (ball (0:ℂ) (R+L)).indicator (fun w => ‖w‖⁻¹)
  have finiteWeight : Integrable weight := inverse_weight _
  have measurablePath : AEMeasurable (fun p : ℝ × ℂ => P.γ p.1) (μ.prod volume) :=
    ((P.cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have measurableKernel : AEStronglyMeasurable (uncurry (kernel P g)) (μ.prod volume) :=
    ((continuousData.measurable.comp measurable_snd).aemeasurable.mul
      ((measurablePath.sub measurable_snd.aemeasurable).inv.mul
        ((measurable_deriv P.γ).comp measurable_fst).aemeasurable)).aestronglyMeasurable
  have majorant (t : ℝ) (ht : t ∈ Ioc P.a P.b) (z : ℂ) :
      ‖kernel P g t z‖ ≤ weight (z - P.γ t) * (M * ‖deriv P.γ t‖) := by
    by_cases near : z - P.γ t ∈ ball (0:ℂ) (R+L)
    · simp only [kernel,norm_mul,norm_inv,weight,indicator_of_mem near,norm_sub_rev (P.γ t)]
      calc
        _ ≤ M * (‖z - P.γ t‖⁻¹ * ‖deriv P.γ t‖) :=
          mul_le_mul_of_nonneg_right (bound _) (by positivity)
        _ = _ := by ring
    have far : R ≤ ‖z‖ := by
      by_contra! small
      exact near (mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt
        (add_lt_add_of_lt_of_le small (pathBound t (Ioc_subset_Icc_self ht)))))
    simp [kernel,weight,indicator_of_notMem near,outside z far]
  have integrableVelocity : Integrable (fun t => ‖deriv P.γ t‖) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le P.ab.le).mp P.pieces.velocity.norm
  rw [integrable_prod_iff measurableKernel]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine ((finiteWeight.comp_sub_right (P.γ t)).mul_const
      (M * ‖deriv P.γ t‖)).mono' ?_ (Eventually.of_forall (majorant t ht))
    change AEStronglyMeasurable (fun z : ℂ => g z * ((P.γ t - z)⁻¹ * deriv P.γ t)) volume
    exact (continuousData.measurable.mul
      (((measurable_const (a := P.γ t)).sub measurable_id).inv.mul
        (measurable_const (a := deriv P.γ t)))).aestronglyMeasurable
  refine ((integrableVelocity.const_mul M).const_mul (∫ w, weight w)).mono'
    measurableKernel.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have estimate := norm_integral_le_of_norm_le (f := fun z => ‖kernel P g t z‖)
    ((finiteWeight.comp_sub_right (P.γ t)).mul_const
    (M * ‖deriv P.γ t‖)) (Eventually.of_forall fun z => by
      simpa only [norm_norm] using majorant t ht z)
  rw [integral_mul_const,integral_sub_right_eq_self] at estimate
  exact estimate

private lemma reproduce (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f)
    (w : ℂ) : (∫ z : ℂ, Dbar f z * (w-z)⁻¹) = π * f w := by
  let L := ContinuousLinearMap.id ℝ ℂ
  have identity : -(π : ℂ)⁻¹ * (∫ z : ℂ, z⁻¹ * Dbar f (w + z)) = f w :=
    p133_l63 (L := L) (fun _ => rfl) smooth compact w
  rw [← integral_add_left_eq_self (fun z : ℂ => Dbar f z * (w-z)⁻¹) w, ← identity]
  simp only [sub_add_cancel_left,inv_neg,mul_neg,integral_neg,
    mul_comm (Dbar f _),mul_neg,neg_mul]
  field_simp

-- The singular kernel is integrable in the two variables together.
-- Thus exchanging the two integrals gives the winding number as weight.
lemma smoothGreenIntegrable (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    Integrable (fun z => Dbar f z * Winding P z) ∧
      LineIntegral P f = (2 * I) * ∫ z, Dbar f z * Winding P z := by
  have continuousBar : Continuous (Dbar f) := by
    have cont := smooth.continuous_fderiv (by simp)
    exact ((cont.clm_apply continuous_const).add
      (continuous_const.mul (cont.clm_apply continuous_const))).div_const 2
  have compactBar : HasCompactSupport (Dbar f) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (tsupport f) from compact) ?_
    intro z hz
    by_contra outside
    apply hz
    simp [Dbar,p007_l61,fderiv_of_notMem_tsupport ℝ outside]
  have swap := integral_integral_swap (f := kernel P (Dbar f))
    (integrableKernel P continuousBar compactBar)
  have inner (t : ℝ) : (∫ z, kernel P (Dbar f) t z) =
      π * (f (P.γ t) * deriv P.γ t) := by
    simp only [kernel,← mul_assoc,integral_mul_const,reproduce smooth compact]
  have outer (z : ℂ) : (∫ t in Ioc P.a P.b, kernel P (Dbar f) t z) =
      period * (Dbar f z * Winding P z) := by
    simp only [kernel,integral_const_mul,Winding,p205_l28,LineIntegral,p204_l26,
      intervalIntegral.integral_of_le P.ab.le]
    field_simp [period_ne]
  constructor
  · have finite := (integrableKernel P continuousBar compactBar).integral_prod_right
    have scaled := finite.const_mul period⁻¹
    apply scaled.congr
    filter_upwards with z
    change period⁻¹ * (∫ t in Ioc P.a P.b, kernel P (Dbar f) t z) = _
    rw [outer,inv_mul_cancel_left₀ period_ne]
  simp only [inner,outer,integral_const_mul] at swap
  unfold LineIntegral p204_l26
  rw [intervalIntegral.integral_of_le P.ab.le]
  apply mul_left_cancel₀ (show (π : ℂ) ≠ 0 from by exact_mod_cast Real.pi_ne_zero)
  rw [swap]
  unfold period
  ring

lemma smoothGreen (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    LineIntegral P f = (2 * I) * ∫ z, Dbar f z * Winding P z :=
  (smoothGreenIntegrable P smooth compact).2

open scoped NNReal

-- Split each regular arc into parameter intervals of length r/L,
-- where L bounds the speed. The total of the covering radii stays bounded.
private lemma cover {γ : ℝ → ℂ} {a b : ℝ} (pieces : Pieces γ a b)
    (cont : ContinuousOn γ (Icc a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ centers : List ℂ,
      centers.length * r ≤ C ∧ (∀ z ∈ centers, z ∈ γ '' Icc a b) ∧
      ∀ t ∈ Icc a b, ∃ z ∈ centers, γ t ∈ ball z r := by
  induction pieces with
  | @arc a b ab v cv _ derivative =>
    obtain ⟨M,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cv
    let L : ℝ≥0 := ⟨|M|+1,by positivity⟩
    have positive : 0 < (L : ℝ) := by change 0 < |M|+1; positivity
    have lip : LipschitzOnWith L γ (Icc a b) := by
      have interior : LipschitzOnWith L γ (Ioo a b) := by
        apply (convex_Ioo a b).lipschitzOnWith_of_nnnorm_deriv_le
          (fun t ht => (derivative t ht).differentiableAt)
        intro t ht
        rw [(derivative t ht).deriv]
        change ‖v t‖ ≤ |M| + 1
        exact (bound t (Ioo_subset_Icc_self ht)).trans (by linarith [le_abs_self M])
      rw [← closure_Ioo ab.ne] at cont ⊢
      exact interior.closure cont
    refine ⟨(b-a)*L + 1,by have := sub_pos.mpr ab; positivity,fun r hr small => ?_⟩
    let d := r / (L : ℝ)
    have dpos : 0 < d := by unfold d; positivity
    let N := ⌊(b-a)/d⌋₊
    let x (i : ℕ) := a + i*d
    have boundN := (le_div_iff₀ dpos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ab.le) dpos.le))
    change (N : ℝ) * d ≤ b-a at boundN
    have inside (i : ℕ) (hi : i ≤ N) : x i ∈ Icc a b := by
      have u := (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ N by exact_mod_cast hi) dpos.le).trans boundN
      exact ⟨le_add_of_nonneg_right (by positivity),by unfold x; linarith⟩
    refine ⟨(List.range (N+1)).map (γ ∘ x), ?_, ?_, ?_⟩
    · simp only [List.length_map,List.length_range,Nat.cast_add,Nat.cast_one]
      have length := mul_le_mul_of_nonneg_right boundN positive.le
      rw [mul_assoc,show d * (L:ℝ) = r from div_mul_cancel₀ r positive.ne'] at length
      linarith
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact ⟨x i, inside i (Nat.le_of_lt_succ (List.mem_range.mp hi)), rfl⟩
    intro t ht
    let i := ⌊(t-a)/d⌋₊
    have iN : i ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) dpos.le)
    refine ⟨γ (x i),List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le iN),rfl⟩,?_⟩
    have lower : (i:ℝ)*d ≤ t-a :=
      (le_div_iff₀ dpos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) dpos.le))
    have upper : t-a < ((i:ℝ)+1)*d := (div_lt_iff₀ dpos).mp (Nat.lt_floor_add_one _)
    refine mem_ball.mpr ((lip.dist_le_mul t ht (x i) (inside i iN)).trans_lt ?_)
    rw [Real.dist_eq,abs_of_nonneg (show 0 ≤ t-x i by unfold x; linarith),mul_comm]
    exact (lt_div_iff₀ positive).mp (show t-x i < d by unfold x; linarith)
  | @cut a c b ac cb _ _ left right =>
    have l : Icc a c ⊆ Icc a b := Icc_subset_Icc_right cb.le
    have r : Icc c b ⊆ Icc a b := Icc_subset_Icc_left ac.le
    obtain ⟨C,hC,first⟩ := left (cont.mono l)
    obtain ⟨D,hD,second⟩ := right (cont.mono r)
    refine ⟨C+D,add_pos hC hD,fun δ pos small => ?_⟩
    obtain ⟨A,aLength,aCenter,aCovers⟩ := first δ pos small
    obtain ⟨B,bLength,bCenter,bCovers⟩ := second δ pos small
    refine ⟨A++B,?_,?_,?_⟩
    · simpa only [List.length_append,Nat.cast_add,add_mul] using add_le_add aLength bLength
    · intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact image_mono l (aCenter z h)
      · exact image_mono r (bCenter z h)
    intro t ht
    rcases le_total t c with h|h
    · obtain ⟨z,m,near⟩ := aCovers t ⟨ht.1,h⟩
      exact ⟨z,List.mem_append_left _ m,near⟩
    obtain ⟨z,m,near⟩ := bCovers t ⟨h,ht.2⟩
    exact ⟨z,List.mem_append_right _ m,near⟩

private lemma area (z : ℂ) {r : ℝ} (positive : 0 < r) :
    volume.real (closedBall z r) = r^2 * π := by
  simp [Measure.real,Complex.volume_closedBall,ENNReal.toReal_ofReal positive.le]

lemma nullTrace : volume (Trace P) = 0 := by
  have compact : IsCompact (Trace P) := isCompact_Icc.image_of_continuousOn P.cont
  rw [← measureReal_eq_zero_iff compact.measure_lt_top.ne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) measureReal_nonneg
  obtain ⟨C,_,discs⟩ := cover P.pieces P.cont
  obtain ⟨δ,good,small⟩ := exists_pos_mul_lt pos (|C| * π)
  let r := min δ 1
  have hr : 0 < r := lt_min good one_pos
  obtain ⟨centers,cost,_,covered⟩ := discs r hr (min_le_right _ _)
  have estimate (A : List ℂ) :
      volume.real {z | ∃ a ∈ A, z ∈ ball a r} ≤ A.length * (r^2*π) := by
    induction A with
    | nil => simp
    | cons a A ih =>
      let V := {z : ℂ | ∃ b ∈ A, z ∈ ball b r}
      have e : {z : ℂ | ∃ b ∈ a::A, z ∈ ball b r} = ball a r ∪ V := by
        ext; simp [V,or_and_right,exists_or]
      rw [e,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_mono ball_subset_closedBall (isCompact_closedBall a r).measure_lt_top.ne).trans_eq
          (area a hr)) ih)
  have bounded (A : List ℂ) : Bornology.IsBounded {z | ∃ a ∈ A, z ∈ ball a r} := by
    induction A with
    | nil => simp
    | cons a A ih =>
      exact (isBounded_ball (x := a) (r := r) |>.union ih).subset (by
        rintro z ⟨b,hb,hz⟩
        rcases List.mem_cons.mp hb with eq|h
        · exact Or.inl (eq ▸ hz)
        · exact Or.inr ⟨b,h,hz⟩)
  calc
    _ ≤ volume.real {z | ∃ a ∈ centers, z ∈ ball a r} :=
      measureReal_mono (by rintro _ ⟨t,ht,rfl⟩; exact covered t ht)
        (bounded centers).measure_lt_top.ne
    _ ≤ centers.length * (r^2*π) := estimate centers
    _ = (centers.length*r) * π * r := by ring
    _ ≤ |C| * π * δ := by
      gcongr
      · exact cost.trans (le_abs_self C)
      · exact min_le_left _ _
    _ ≤ _ := by simpa using small.le

-- All the discs use translates and dilates of one fixed smooth cutoff.
private def cap : ContDiffBump (0 : ℂ) := ⟨1,2,one_pos,one_lt_two⟩

private def cutoff (a : ℂ) (r : ℝ) (z : ℂ) := cap (r⁻¹ • (z-a))

private lemma capSmooth : ContDiff ℝ 1 (⇑cap) := cap.contDiff

private lemma cutoffSmooth (a : ℂ) (r : ℝ) : ContDiff ℝ 1 (cutoff a r) :=
  capSmooth.comp (show ContDiff ℝ 1 (fun z : ℂ => r⁻¹ • (z-a)) from
    (contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := a))))

private lemma scaledDist {a z : ℂ} {r : ℝ} (pos : 0 < r) :
    dist (r⁻¹ • (z-a)) (0:ℂ) = dist z a / r := by
  rw [dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos pos,dist_eq_norm_sub,
    div_eq_inv_mul]

private lemma cutoffOne {a z : ℂ} {r : ℝ} (pos : 0 < r) (inside : z ∈ ball a r) :
    cutoff a r =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [isOpen_ball.mem_nhds inside] with w hw
  apply cap.one_of_mem_closedBall
  rw [mem_closedBall,scaledDist pos]
  exact (div_le_one pos).mpr (mem_ball.mp hw).le

private lemma cutoffZero {a z : ℂ} {r : ℝ} (pos : 0 < r) (outside : z ∉ closedBall a (2*r)) :
    cutoff a r =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds outside] with w hw
  apply cap.zero_of_le_dist
  rw [scaledDist pos]
  exact (le_div_iff₀ pos).mpr (not_le.mp (mt mem_closedBall.mpr hw)).le

private lemma barBound {b : ℂ → ℝ} {z : ℂ} (diff : DifferentiableAt ℝ b z) :
    ‖Dbar (fun w => (b w : ℂ)) z‖ ≤ ‖fderiv ℝ b z‖ := by
  have d := (ofRealCLM.hasFDerivAt (x := b z)).comp z diff.hasFDerivAt
  change ‖Dbar (ofRealCLM ∘ b) z‖ ≤ _
  rw [Dbar,p007_l61,d.fderiv,norm_div,Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_add_le _ _).trans ?_)
  simp only [ContinuousLinearMap.comp_apply,ofRealCLM_apply,norm_mul,norm_I,
    one_mul,norm_real]
  have x := (fderiv ℝ b z).le_opNorm 1
  have y := (fderiv ℝ b z).le_opNorm I
  rw [norm_one,mul_one] at x
  rw [norm_I,mul_one] at y
  linarith

private lemma cutoffBound :
    ∃ K : ℝ, 0 < K ∧ ∀ (a z : ℂ) (r : ℝ), 0 < r →
      ‖Dbar (fun w => (cutoff a r w : ℂ)) z‖ ≤ K / r := by
  obtain ⟨M,bound⟩ := (cap.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (capSmooth.continuous_fderiv (by simp))
  refine ⟨|M|+1,by positivity,fun a z r pos => ?_⟩
  apply (barBound ((cutoffSmooth a r).differentiable one_ne_zero z)).trans
  let L := r⁻¹ • (ContinuousLinearMap.id ℝ ℂ)
  have comp := (capSmooth.differentiable (by simp) (L (z-a))).hasFDerivAt.comp z
    ((L.hasFDerivAt (x := z-a)).comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a))
  change ‖fderiv ℝ (cap ∘ L ∘ fun w => id w-a) z‖ ≤ _
  rw [comp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simp only [ContinuousLinearMap.comp_id,L,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_of_pos pos,ContinuousLinearMap.norm_id, mul_one,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((bound _).trans (by linarith [le_abs_self M])) (by positivity)

private def blend (a : ℂ) (r : ℝ) (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  c + (1 - (cutoff a r z : ℂ)) * (g z - c)

variable {a z c : ℂ} {r K ε : ℝ}

private lemma blendAway (positive : 0 < r) (outside : z ∉ closedBall a (2*r)) :
    blend a r c g =ᶠ[𝓝 z] g := by
  filter_upwards [cutoffZero positive outside] with w hw
  simp [blend,hw]

private lemma blendSmooth (positive : 0 < r)
    (regular : ContDiffAt ℝ 1 g z ∨ z ∈ ball a r) :
    ContDiffAt ℝ 1 (blend a r c g) z := by
  rcases regular with smooth|near
  · have d : ContDiffAt ℝ 1 (fun w => (cutoff a r w : ℂ)) z :=
      (ofRealCLM.contDiff.comp (cutoffSmooth a r)).contDiffAt
    exact contDiffAt_const.add ((contDiffAt_const.sub d).mul (smooth.sub contDiffAt_const))
  apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
  filter_upwards [cutoffOne positive near] with w hw
  simp [blend,hw]

private lemma blendClose (first : ‖g z - f z‖ ≤ ε) (second : ‖c - f z‖ ≤ ε) :
    ‖blend a r c g z - f z‖ ≤ ε := by
  let b := cutoff a r z
  have lo : 0 ≤ b := cap.nonneg
  have hi : b ≤ 1 := cap.le_one
  rw [show blend a r c g z - f z =
      ((1-b : ℝ):ℂ) * (g z - f z) + (b:ℂ) * (c - f z) by
    unfold blend; push_cast; dsimp only [b]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
  exact (add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left second lo)).trans_eq (by ring)

private lemma blendBar (smooth : ContDiffAt ℝ 1 g z)
    (first : ‖g z - f z‖ ≤ ε) (second : ‖c - f z‖ ≤ ε)
    (bound : ‖Dbar (fun w => (cutoff a r w : ℂ)) z‖ ≤ K) :
    ‖Dbar (blend a r c g) z‖ ≤ ‖Dbar g z‖ + 2*ε*K := by
  let b (w : ℂ) := (cutoff a r w : ℂ)
  have diff : DifferentiableAt ℝ b z :=
    (ofRealCLM.contDiff.comp (cutoffSmooth a r)).differentiable one_ne_zero _
  have e : Dbar (blend a r c g) z = (1 - b z) * Dbar g z - (g z - c) * Dbar b z := by
    change Dbar (fun w => c + ((fun x => 1-b x) * (fun x => g x-c)) w) z = _
    simp only [Dbar,p007_l61,fderiv_const_add,
      fderiv_mul (c := fun w => 1-b w) (d := fun w => g w-c)
        ((differentiableAt_const (1:ℂ)).sub diff)
        ((smooth.differentiableAt one_ne_zero).sub_const c),fderiv_const_sub,fderiv_sub_const,
      add_apply,smul_apply,neg_apply,smul_eq_mul]
    ring
  have coeff : ‖1 - b z‖ ≤ 1 := by
    unfold b
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (show cutoff a r z ≤ 1 from cap.le_one))]
    exact sub_le_self _ cap.nonneg
  have close := (norm_sub_le_norm_sub_add_norm_sub (g z) (f z) c).trans
    (add_le_add first (by rwa [norm_sub_rev] : ‖f z-c‖ ≤ ε))
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) coeff)
    (mul_le_mul (by rwa [two_mul]) bound (norm_nonneg _)
      (by rw [two_mul]; exact (norm_nonneg _).trans close))

variable {U : Set ℂ}
-- Work one disc at a time. On the inner disc the coefficient of the
-- old function vanishes, so no boundary derivative of f is needed.
-- Choose r small enough that the bounded derivative of f also fits
-- under εK/r. The L¹ cost of each replacement is then at most 16πKεr.
private lemma approximate (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (regular : ContDiffOn ℝ 1 f U)
    (small : ∀ z ∈ U, ‖Dbar f z‖ ≤ ε*(K/r)) (positive : 0 < r) (tolerance : 0 < ε)
    (variation : ∀ a ∈ frontier U, ∀ z ∈ closure U,
      z ∈ closedBall a (2*r) → ‖f a - f z‖ ≤ ε)
    (Kpos : 0 < K) (estimate : ∀ a z : ℂ, ‖Dbar (fun w => (cutoff a r w : ℂ)) z‖ ≤ K / r)
    (A : List ℂ) (centers : ∀ a ∈ A, a ∈ frontier U) :
    ∃ (g : ℂ → ℂ) (M : ℂ → ℝ), HasCompactSupport g ∧
      (∀ z, z ∉ frontier U ∨ (∃ a ∈ A, z ∈ ball a r) → ContDiffAt ℝ 1 g z) ∧
      (∀ z ∈ closure U, ‖g z - f z‖ ≤ ε) ∧
      (∀ z ∈ U, ‖Dbar g z - Dbar f z‖ ≤ M z) ∧ (∀ z, 0 ≤ M z) ∧ Integrable M ∧
      (∫ z, M z) = A.length * r * (16 * π * K) * ε := by
  induction A with
  | nil =>
    let g := (closure U).indicator f
    have compact : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact bounded.isCompact_closure
        support_indicator_subset
    have same (z : ℂ) (hz : z ∈ U) : g =ᶠ[𝓝 z] f := by
      filter_upwards [opened.mem_nhds hz] with w hw
      exact indicator_of_mem (subset_closure hw) _
    refine ⟨g,fun _ => 0,compact,?_,?_,?_,fun _ => le_rfl,integrable_zero _ _ _,by simp⟩
    · intro z h
      simp only [List.not_mem_nil,false_and,exists_false,or_false] at h
      by_cases inside : z ∈ U
      · exact (regular.contDiffAt (opened.mem_nhds inside)).congr_of_eventuallyEq (same z inside)
      have outside : z ∉ closure U := fun hz => h ⟨hz,fun hi => inside (interior_subset hi)⟩
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with w hw
      exact indicator_of_notMem hw _
    · intro z hz
      simpa [g,indicator_of_mem hz] using tolerance.le
    intro z hz
    simp [Dbar,p007_l61,(same z hz).fderiv_eq]
  | cons a A ih =>
    obtain ⟨g,M,compact,smooth,close,bar,nonneg,finite,total⟩ :=
      ih fun z hz => centers z (List.mem_cons_of_mem _ hz)
    let B := closedBall a (2*r)
    let H := B.indicator (fun _ => 4*ε*(K/r))
    have finiteH : Integrable H := (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    have near := variation a (centers a List.mem_cons_self)
    refine ⟨blend a r (f a) g,fun z => M z + H z,?_,?_,?_,?_,?_,finite.add finiteH,?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact
        ((show IsCompact (tsupport g) from compact).union (isCompact_closedBall a (2*r))) ?_
      intro z hz
      by_cases inside : z ∈ B
      · exact Or.inr inside
      refine Or.inl (subset_closure (show g z ≠ 0 from ?_))
      rwa [← (blendAway (g := g) (c := f a) positive inside).eq_of_nhds]
    · intro z h
      apply blendSmooth positive
      rcases h with outside|⟨b,hb,inBall⟩
      · exact Or.inl (smooth z (Or.inl outside))
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inr inBall
      exact Or.inl (smooth z (Or.inr ⟨b,hb,inBall⟩))
    · intro z hz
      by_cases inside : z ∈ B
      · exact blendClose (close z hz) (near z hz inside)
      rw [(blendAway positive inside).eq_of_nhds]
      exact close z hz
    · intro z hz
      change _ ≤ M z + H z
      have regular := smooth z (Or.inl (fun h => h.2 (opened.interior_eq.symm ▸ hz)))
      by_cases inside : z ∈ B
      · rw [show H z = 4*ε*(K/r) from indicator_of_mem inside _]
        have capEstimate := blendBar regular (close z (subset_closure hz))
          (near z (subset_closure hz) inside) (estimate a z)
        apply (norm_sub_le _ _).trans
        have old := norm_le_norm_sub_add (Dbar g z) (Dbar f z)
        linarith [bar z hz,small z hz]
      have eq : blend a r (f a) g =ᶠ[𝓝 z] g := blendAway positive inside
      simpa only [Dbar,p007_l61,eq.fderiv_eq,H,indicator_of_notMem inside,add_zero] using bar z hz
    · intro z
      exact add_nonneg (nonneg z) (indicator_nonneg (fun _ _ => by positivity) _)
    rw [integral_add finite finiteH,total,integral_indicator measurableSet_closedBall,
      setIntegral_const,area a (by positivity : 0 < 2*r),smul_eq_mul,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

/-- The total radius of covers by equal small discs stays bounded. -/
def SmallCover (S : Set ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ centers : List ℂ,
    centers.length * r ≤ C ∧ (∀ z ∈ centers, z ∈ S) ∧
      ∀ w ∈ S, ∃ z ∈ centers, w ∈ ball z r

lemma traceCover : SmallCover (Trace P) := by
  obtain ⟨C,pos,discs⟩ := cover P.pieces P.cont
  refine ⟨C,pos,fun r hr small => ?_⟩
  obtain ⟨centers,cost,inside,covers⟩ := discs r hr small
  refine ⟨centers,cost,inside,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact covers t ht

lemma SmallCover.union {S T : Set ℂ} (left : SmallCover S) (right : SmallCover T) :
    SmallCover (S ∪ T) := by
  obtain ⟨C,hC,first⟩ := left
  obtain ⟨D,hD,second⟩ := right
  refine ⟨C+D,add_pos hC hD,fun r pos small => ?_⟩
  obtain ⟨A,aLength,aCenter,aCovers⟩ := first r pos small
  obtain ⟨B,bLength,bCenter,bCovers⟩ := second r pos small
  refine ⟨A++B,?_,?_,?_⟩
  · simpa only [List.length_append,Nat.cast_add,add_mul] using add_le_add aLength bLength
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact Or.inl (aCenter z h)
    exact Or.inr (bCenter z h)
  intro w hw
  rcases hw with h|h
  · obtain ⟨z,m,near⟩ := aCovers w h
    exact ⟨z,List.mem_append_left _ m,near⟩
  obtain ⟨z,m,near⟩ := bCovers w h
  exact ⟨z,List.mem_append_right _ m,near⟩

/-- Green's formula for a bounded region using the index of its oriented
boundary. Smooth tests need no regularity of the boundary beyond the
path integrals. The cover controls the error of replacing the trace. -/
lemma green (A : Contour) (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : A.K = frontier U) (discs : SmallCover A.K) (null : volume A.K = 0)
    (windingOne : ∀ z ∈ U, A.index z = 1)
    (windingZero : ∀ z ∉ A.K, z ∉ U → A.index z = 0)
    (tests : ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → HasCompactSupport g →
      A.J g = (2*I) * ∫ z, Dbar g z * A.index z)
    (continuous : ContinuousOn f (closure U)) (regular : ContDiffOn ℝ 1 f U)
    {B : ℝ} (bound : ∀ z ∈ U, ‖Dbar f z‖ ≤ B) (integrable : IntegrableOn (Dbar f) U) :
    A.J f = (2*I) * ∫ z in U, Dbar f z := by
  obtain ⟨L,_,length⟩ := A.estimate
  obtain ⟨C,hC,discs⟩ := discs
  obtain ⟨K,hK,uniform⟩ := cutoffBound
  apply eq_of_sub_eq_zero
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε,pos,small⟩ := exists_pos_mul_lt hδ (L + ‖2*I‖ * (C * (16*π*K)))
  obtain ⟨d,hd,oscillation⟩ := Metric.uniformContinuousOn_iff.mp
    (bounded.isCompact_closure.uniformContinuousOn_of_continuous continuous) ε pos
  let r := min (min (d/3) (ε*K/(|B|+1))) 1
  have hr : 0 < r := by unfold r; positivity
  have smallRadius (z : ℂ) (hz : z ∈ U) : ‖Dbar f z‖ ≤ ε*(K/r) := by
    rw [← mul_div_assoc,le_div_iff₀ hr]
    have le : r ≤ ε*K/(|B|+1) := (min_le_left _ _).trans (min_le_right _ _)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((bound z hz).trans (by linarith [le_abs_self B]))
      hr.le).trans ((le_div_iff₀ (by positivity : 0 < |B|+1)).mp le)
  obtain ⟨centers,cost,onPath,covers⟩ := discs r hr (min_le_right _ _)
  have variation (a) (ha : a ∈ frontier U) (z) (hz : z ∈ closure U)
      (near : z ∈ closedBall a (2*r)) : ‖f a - f z‖ ≤ ε := by
    rw [← dist_eq_norm_sub]
    apply (oscillation a (frontier_subset_closure ha) z hz ?_).le
    rw [dist_comm]
    linarith [mem_closedBall.mp near,
      show r ≤ d/3 from (min_le_left _ _).trans (min_le_left _ _)]
  obtain ⟨g,M,compact,regular,close,bar,nonneg,finite,total⟩ :=
    approximate opened bounded regular smallRadius hr pos variation hK
      (fun a z => uniform a z r hr) centers (by rw [← boundary];exact onPath)
  have smooth : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    apply regular
    by_cases hz : z ∈ A.K
    · exact Or.inr (covers z hz)
    exact Or.inl (by rwa [← boundary])
  have along : A.K ⊆ closure U := boundary.subset.trans frontier_subset_closure
  have error := length (fun w => g w - f w) ε pos.le (fun w hw => close _ (along hw))
  rw [A.sub smooth.continuous.continuousOn (continuous.mono along),norm_sub_rev] at error
  have smoothBar : Continuous (Dbar g) := by
    have cont := smooth.continuous_fderiv (by simp)
    exact ((cont.clm_apply continuous_const).add
      (continuous_const.mul (cont.clm_apply continuous_const))).div_const 2
  have inside : IntegrableOn (Dbar g) U :=
    (smoothBar.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set subset_closure
  have smoothFormula : A.J g = (2*I) * ∫ z in U, Dbar g z := by
    rw [tests g smooth compact,← integral_indicator opened.measurableSet]
    congr 1
    apply integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with z hz
    by_cases member : z ∈ U
    · rw [windingOne z member,mul_one,indicator_of_mem member]
    rw [windingZero z hz member,mul_zero,indicator_of_notMem member]
  have areaError : ‖(∫ z in U, Dbar g z) - ∫ z in U, Dbar f z‖ ≤ ∫ z, M z := by
    rw [← integral_sub inside integrable,← integral_indicator opened.measurableSet]
    apply norm_integral_le_of_norm_le finite
    filter_upwards with z
    by_cases member : z ∈ U
    · rw [indicator_of_mem member]; exact bar z member
    rw [indicator_of_notMem member,norm_zero]; exact nonneg z
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.J g) _).trans ?_
  calc
    _ ≤ L*ε + ‖2*I‖ * (C * (16*π*K) * ε) := by
      apply add_le_add error
      rw [smoothFormula,← mul_sub,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply areaError.trans
      rw [total]
      gcongr
    _ = (L + ‖2*I‖ * (C * (16*π*K))) * ε := by ring
    _ ≤ _ := by simpa using small.le

-- Along the interior of an arc, a continuous logarithm agrees locally
-- with the principal logarithm of a quotient near one, up to a constant.
lemma branchDerivative {γ L : ℝ → ℂ} {a b t : ℝ} {z v : ℂ}
    (cL : Continuous L) (logarithm : ∀ t ∈ Icc a b, exp (L t) = γ t-z)
    (ht : t ∈ Ioo a b) (velocity : HasDerivAt γ v t) :
    HasDerivAt L ((γ t-z)⁻¹ * v) t := by
  have nonzero : γ t-z ≠ 0 := (logarithm t (Ioo_subset_Icc_self ht)) ▸ exp_ne_zero _
  have good : (γ t-z)/(γ t-z) ∈ slitPlane := by rw [div_self nonzero]; exact one_mem_slitPlane
  have diff := ((velocity.sub_const z).div_const (γ t-z)).clog_real good
  have localLog : L =ᶠ[𝓝 t] fun s => log ((γ s-z)/(γ t-z)) + L t := by
    have near : ∀ᶠ s in 𝓝 t, (L s - L t).im ∈ Ioo (-π) π :=
      (continuous_im.comp (cL.sub continuous_const)).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
    filter_upwards [near,Icc_mem_nhds ht.1 ht.2] with s hs h
    rw [← logarithm s h,← logarithm t (Ioo_subset_Icc_self ht),← exp_sub,
      log_exp hs.1 hs.2.le,sub_add_cancel]
  apply (diff.add_const (L t)).congr_of_eventuallyEq localLog |>.congr_deriv
  simp only [div_self nonzero,inv_one,one_mul,div_eq_inv_mul]

-- Equal winding numbers give a single-valued logarithm of the quotient
-- on the trace. Simplicity is needed for descent from the parameter.
lemma branchIntegral {γ : ℝ → ℂ} {a b : ℝ} (pieces : Pieces γ a b)
    (cont : ContinuousOn γ (Icc a b)) {z : ℂ} {L : ℝ → ℂ}
    (cL : Continuous L) (logarithm : ∀ t ∈ Icc a b, exp (L t) = γ t-z) :
    (∫ t in a..b, (γ t - z)⁻¹ * deriv γ t) = L b - L a := by
  have avoid (t) (ht : t ∈ Icc a b) : γ t-z ≠ 0 := (logarithm t ht) ▸ exp_ne_zero _
  have regular := (cont.sub (continuousOn_const (c := z))).inv₀ avoid
  induction pieces with
  | @arc a b ab v cv nz d =>
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab.le cL.continuousOn ?_
      ((Pieces.arc ab v cv nz d).velocity.continuousOn_mul (by rwa [uIcc_of_le ab.le]))
    intro t ht
    rw [(d t ht).deriv]
    exact branchDerivative cL logarithm ht (d t ht)
  | @cut a c b ac cb left right il ir =>
    have l : Icc a c ⊆ Icc a b := Icc_subset_Icc_right cb.le
    have r : Icc c b ⊆ Icc a b := Icc_subset_Icc_left ac.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (left.velocity.continuousOn_mul (g := fun t => (γ t-z)⁻¹)
        (by rw [uIcc_of_le ac.le]; exact regular.mono l))
      (right.velocity.continuousOn_mul
        (by rw [uIcc_of_le cb.le]; exact regular.mono r))]
    rw [il (cont.mono l) (fun t ht => logarithm t (l ht)) (fun t ht => avoid t (l ht))
        (regular.mono l),
      ir (cont.mono r) (fun t ht => logarithm t (r ht)) (fun t ht => avoid t (r ht))
        (regular.mono r)]
    ring

lemma pathLog {z : ℂ} (avoid : z ∉ Trace P) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t ∈ Icc P.a P.b, exp (L t) = P.γ t-z) ∧
      period * Winding P z = L P.b - L P.a := by
  let G (t : ℝ) := IccExtend P.ab.le ((Icc P.a P.b).restrict P.γ) t - z
  have c : Continuous G :=
    ((continuousOn_iff_continuous_restrict.mp P.cont).comp continuous_projIcc).sub continuous_const
  have nz : 0 ∉ G '' univ := by
    rintro ⟨t,_,h⟩
    exact avoid ⟨_,(projIcc P.a P.b P.ab.le t).property,sub_eq_zero.mp h⟩
  letI := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
  obtain ⟨L,reg,e⟩ := exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (univ : Set ℝ) from inferInstanceAs (SimplyConnectedSpace _))
    isOpen_univ c.continuousOn nz
  have identity (t) (ht : t ∈ Icc P.a P.b) : exp (L t) = P.γ t-z := by
    simpa [G,IccExtend_of_mem P.ab.le _ ht] using e (mem_univ t)
  have continuousL := continuousOn_univ.mp reg
  refine ⟨L,continuousL,identity,?_⟩
  rw [Winding,p205_l28,mul_inv_cancel_left₀ period_ne]
  exact branchIntegral P.pieces P.cont continuousL identity

lemma descend (simple : SimplePath P) (closed : ClosedPath P)
    {L : ℝ → ℂ} (c : Continuous L) (ends : L P.a = L P.b) :
    ∃ D : ℂ → ℂ, Continuous D ∧ ∀ t ∈ Icc P.a P.b, D (P.γ t) = L t := by
  let p : C(Icc P.a P.b,Trace P) := ⟨fun t => ⟨P.γ t,⟨_,t.property,rfl⟩⟩,
    (continuousOn_iff_continuous_restrict.mp P.cont).subtype_mk _⟩
  have surj : Surjective p := by
    rintro ⟨z,t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩
  have quotient := p.continuous.isClosedMap.isQuotientMap p.continuous surj
  let l : C(Icc P.a P.b,ℂ) := ⟨_,c.comp continuous_subtype_val⟩
  have rep (t : Icc P.a P.b) : ∃ u ∈ Ioc P.a P.b, P.γ u = P.γ t ∧ L u = L t := by
    rcases t.property.1.eq_or_lt with h|h
    · exact ⟨P.b,right_mem_Ioc.mpr P.ab,by rw [← h];exact closed.symm,by rw [← h];exact ends.symm⟩
    exact ⟨t,⟨h,t.property.2⟩,rfl,rfl⟩
  have same : FactorsThrough l p := by
    intro s t h
    obtain ⟨u,hu,eu,lu⟩ := rep s
    obtain ⟨v,hv,ev,lv⟩ := rep t
    have eq : u = v := simple hu hv (eu.trans ((congrArg Subtype.val h).trans ev.symm))
    exact lu.symm.trans ((congrArg L eq).trans lv)
  let d := quotient.lift l same
  have compact : IsCompact (Trace P) := isCompact_Icc.image_of_continuousOn P.cont
  obtain ⟨X,hX⟩ := ContinuousMap.exists_restrict_eq compact.isClosed
    (⟨fun x => (d x).re,continuous_re.comp d.continuous⟩ : C(Trace P,ℝ))
  obtain ⟨Y,hY⟩ := ContinuousMap.exists_restrict_eq compact.isClosed
    (⟨fun x => (d x).im,continuous_im.comp d.continuous⟩ : C(Trace P,ℝ))
  refine ⟨fun z => (X z:ℂ) + (Y z:ℂ)*I,by fun_prop,fun t ht => ?_⟩
  let s : Icc P.a P.b := ⟨t,ht⟩
  have eq : d (p s) = L t := DFunLike.congr_fun (quotient.lift_comp l same) s
  have x : X (P.γ t) = (d (p s)).re := DFunLike.congr_fun hX (p s)
  have y : Y (P.γ t) = (d (p s)).im := DFunLike.congr_fun hY (p s)
  dsimp only
  rw [x,y,eq,re_add_im]

-- A nonvanishing map on the plane cannot agree with z ↦ z-a at
-- infinity. Its continuous logarithm would give index zero on a large circle.
lemma largeCircle {a : ℂ} {U : Set ℂ} (bounded : Bornology.IsBounded U)
    {F : ℂ → ℂ} (cont : Continuous F) (nonzero : ∀ z, F z ≠ 0)
    (outside : ∀ z ∉ U, F z = z-a) : False := by
  letI := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
  obtain ⟨L,reg,identity⟩ := exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (univ : Set ℂ) from inferInstanceAs (SimplyConnectedSpace _))
    isOpen_univ cont.continuousOn (by rintro ⟨z,_,hz⟩; exact nonzero _ hz)
  obtain ⟨R,big⟩ := bounded.subset_ball a
  let r := |R|+1
  have pos : 0 < r := by unfold r; positivity
  let A := ringPath a pos
  have exterior (w) (hw : w ∈ A.K) : R < dist w a := by
    have m : w ∈ sphere a r := by rw [← ring_trace a pos]; exact hw
    rw [mem_sphere.mp m]
    exact (le_abs_self R).trans_lt (lt_add_one _)
  have eq : A.J (fun w => (w-a)⁻¹) = 0 := by
    apply A.exactForm L
    · apply (continuousOn_id.sub continuousOn_const).inv₀
      intro w hw
      have m : w ∈ sphere a r := by rw [← ring_trace a pos]; exact hw
      exact sub_ne_zero.mpr (ne_of_apply_ne (fun v => dist v a)
        (by dsimp only [id];rw [mem_sphere.mp m,dist_self]; exact pos.ne'))
    intro w hw
    have localEq : exp ∘ L =ᶠ[𝓝 w] fun y => id y - a := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (exterior w hw)] with y hy
      exact (identity (mem_univ y)).trans (outside y (fun h => (mem_ball.mp (big h)).not_ge hy.le))
    have derivative := HasDerivAt.of_comp_left (continuousOn_univ.mp reg).continuousAt
      (hasDerivAt_exp (L w)) ((hasDerivAt_id w).sub_const a) (exp_ne_zero _) localEq
    simpa only [show exp (L w) = w-a from localEq.eq_of_nhds,one_div] using derivative
  have one : period⁻¹ * A.J (fun w => (w-a)⁻¹) = 1 :=
    ring_index_in a pos (mem_ball_self pos)
  rw [eq,mul_zero] at one
  exact zero_ne_one one

private lemma differentIndices (positive : PositiveJordanPath P)
    {U : Set ℂ} (bounded : Bornology.IsBounded U) (boundary : Trace P = frontier U)
    {a b : ℂ} (inside : a ∈ U) (outside : b ∉ U)
    (ha : a ∉ Trace P) (hb : b ∉ Trace P) : Winding P a ≠ Winding P b := by
  classical
  intro same
  obtain ⟨L,cL,l,left⟩ := pathLog P ha
  obtain ⟨R,cR,r,right⟩ := pathLog P hb
  have ends : L P.a - R P.a = L P.b - R P.b := by
    rw [same,right] at left
    linear_combination left
  obtain ⟨D,cD,matchPath⟩ := descend P positive.2.1 positive.1 (cL.sub cR) ends
  let F := U.piecewise (fun z => exp (D z) * (z-b)) (fun z => z-a)
  have cont : Continuous F := by
    refine Continuous.piecewise ?_ (cD.cexp.mul (continuous_id.sub continuous_const))
      (continuous_id.sub continuous_const)
    intro z hz
    rw [← boundary] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    have ne : P.γ t-b ≠ 0 := sub_ne_zero.mpr fun e => hb ⟨t,ht,e⟩
    rw [matchPath t ht,Pi.sub_apply,exp_sub,l t ht,r t ht,div_mul_cancel₀ _ ne]
  refine largeCircle (a := a) bounded cont ?_ (fun z hz => by simp [F,hz])
  intro z
  by_cases hz : z ∈ U
  · simp only [F,piecewise_eq_of_mem _ _ _ hz]
    exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz outside))
  simp only [F,piecewise_eq_of_notMem _ _ _ hz]
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem inside hz).symm

private lemma interiorIndex (positive : PositiveJordanPath P)
    (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : Trace P = frontier U) (hz : z ∈ U) :
    Winding P z = 1 := by
  have off : z ∉ Trace P := by
    rw [boundary]
    exact fun h => h.2 (opened.interior_eq.symm ▸ hz)
  refine positive.2.2 z ⟨off,bounded.subset ?_⟩
  have side : connectedComponentIn (Trace P)ᶜ z ⊆ U ∪ (closure U)ᶜ := by
    intro w hw
    have avoid : w ∉ Trace P := connectedComponentIn_subset _ _ hw
    rw [boundary] at avoid
    by_cases h : w ∈ closure U
    · exact Or.inl (interior_subset (Classical.byContradiction fun ne => avoid ⟨h,ne⟩))
    exact Or.inr h
  exact (isPreconnected_connectedComponentIn.subset_or_subset opened
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun w hw no => no (subset_closure hw))
    side).resolve_right fun h =>
      h (mem_connectedComponentIn (show z ∈ (Trace P)ᶜ from off)) (subset_closure hz)

private lemma vanish (positive : PositiveJordanPath P)
    (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : Trace P = frontier U) (windingOne : ∀ z ∈ U, Winding P z = 1)
    (windingZero : ∀ z ∉ Trace P, z ∉ U → Winding P z = 0)
    (holomorphic : DiffContOnCl ℂ f U) : LineIntegral P f = 0 := by
  have zero : EqOn (Dbar f) 0 U := fun z hz =>
    bar_zero (holomorphic.differentiableOn.differentiableAt (opened.mem_nhds hz))
  have finite : IntegrableOn (Dbar f) U :=
    (integrableOn_zero (s := U)).congr_fun zero.symm opened.measurableSet
  have formula := green (loop P positive.1) opened bounded boundary (traceCover P) (nullTrace P)
    windingOne windingZero (fun _ h k => smoothGreen P h k) holomorphic.continuousOn
    ((holomorphic.differentiableOn.contDiffOn (n := 1) opened).restrict_scalars ℝ)
    (B := 0) (fun z hz => by simp [zero hz]) finite
  rw [setIntegral_congr_fun opened.measurableSet zero] at formula
  change (loop P positive.1).J f = 0
  simpa only [Pi.zero_apply,integral_zero,mul_zero] using formula

end JordanGreen

theorem theorem_0_1_1 {U : Set ℂ} (domain : p006_l08 U)
    (bounded : Bornology.IsBounded U) (P : RegularPath)
    (positive : PositiveJordanPath P) (boundary : Trace P = frontier U)
    {f : ℂ → ℂ} (holomorphic : DiffContOnCl ℂ f U) {z : ℂ} (inside : z ∈ U) :
    f z = (2 * π * I)⁻¹ * LineIntegral P (fun w => f w / (w-z)) := by
  have windingOne := fun w hw => JordanGreen.interiorIndex P positive domain.1 bounded
    boundary (z := w) hw
  have windingZero (w) (off : w ∉ Trace P) (outside : w ∉ U) : Winding P w = 0 := by
    apply p205_l53_exterior P positive.1
    refine ⟨off,fun h => ?_⟩
    have avoids : z ∉ Trace P := by
      rw [boundary]
      exact fun m => m.2 (domain.1.interior_eq.symm ▸ inside)
    exact JordanGreen.differentIndices P positive bounded boundary inside outside avoids off
      ((windingOne z inside).trans (positive.2.2 w ⟨off,h⟩).symm)
  exact (p206_l43 (loop P positive.1) domain.1 boundary.subset windingOne).mp
    (fun _ h => JordanGreen.vanish P positive domain.1 bounded boundary windingOne windingZero h)
    f holomorphic z inside

abbrev JordanCauchyFormula := @theorem_0_1_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
