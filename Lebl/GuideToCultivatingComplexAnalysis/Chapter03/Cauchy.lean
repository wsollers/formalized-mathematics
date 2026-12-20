import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Stars
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Filter Metric MeasureTheory Chapter02
open scoped Real
open scoped Topology ComplexConjugate Interval ENNReal
variable {U : Set ℂ} {p z w : ℂ} {r R : ℝ} {f : ℂ → ℂ}

def τ : ℂ := 2*π*I
lemma tau_ne : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

def transform (p : ℂ) (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  τ⁻¹ * (∮ w in C(p,r), f w / (w-z))

theorem exercise_3_2_27 (k : ContinuousOn f (closedBall p r))
    (d : DifferentiableOn ℂ f (ball p r)) (hz : z ∈ ball p r) :
    f z = transform p r f z := by
  have h : DiffContOnCl ℂ f (ball p r) := ⟨d,k.mono closure_ball_subset_closedBall⟩
  simpa only [transform,τ,smul_eq_mul,div_eq_inv_mul] using
    (h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
abbrev BoundaryContinuousFormula := @exercise_3_2_27

theorem theorem_3_2_15 (d : DifferentiableOn ℂ f (closedBall p r)) (hz : z ∈ ball p r) :
    f z = transform p r f z :=
  exercise_3_2_27 d.continuousOn (d.mono ball_subset_closedBall) hz
abbrev DiscCauchyFormula := @theorem_3_2_15

theorem p069_l17 (d : DifferentiableOn ℂ f (closedBall p r)) {g : ℂ → ℂ}
    (k : DifferentiableOn ℂ g (closedBall p r)) (e : EqOn f g (sphere p r)) :
    EqOn f g (ball p r) := by
  intro z hz
  rw [theorem_3_2_15 d hz,theorem_3_2_15 k hz,transform,transform]
  congr 1
  exact circleIntegral.integral_congr (pos_of_mem_ball hz).le fun w hw => by rw [e hw]
abbrev CircleDeterminesInterior := @p069_l17

theorem exercise_3_2_23 (a b : ℂ) (hz : z ∈ ball 0 1) :
    ∃ f : ℂ → ℂ, Continuous f ∧ transform 0 1 f z = a ∧ f z = b := by
  have nz : 1 - (‖z‖ : ℂ) ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show (1:ℝ) ≠ ‖z‖ from (mem_ball_zero_iff.mp hz).ne'))
  let F := fun w : ℂ => a + (b-a) * (1 - (‖w‖:ℂ)) / (1 - (‖z‖:ℂ))
  refine ⟨F,by unfold F; fun_prop,?_,by unfold F; field_simp; ring⟩
  calc
    _ = transform 0 1 (fun _ => a) z := by
      unfold transform
      congr 1
      apply circleIntegral.integral_congr zero_le_one
      intro w hw
      simp [F,show ‖w‖ = 1 by simpa [mem_sphere] using hw]
    _ = _ := (theorem_3_2_15 (f := fun _ => a) (differentiableOn_const a) hz).symm
abbrev PrescribeCentreAndIntegral := @exercise_3_2_23

theorem p070_l03 (hr : 0 < r) :
    transform p r f p = (2*(π:ℂ))⁻¹ * ∫ t in (0:ℝ)..2*π, f (circleMap p r t) := by
  unfold transform circleIntegral
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have h : circleMap 0 r t ≠ 0 := circleMap_ne_center hr.ne'
  dsimp only
  rw [deriv_circleMap,smul_eq_mul,circleMap_sub_center]
  unfold τ
  have a : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [I_ne_zero]
abbrev CentralKernelCancellation := @p070_l03

theorem exercise_3_2_24 (hr : 0 < r) (d : DifferentiableOn ℂ f (closedBall p r)) :
    f p = (2*(π:ℂ))⁻¹ * ∫ t in (0:ℝ)..2*π, f (circleMap p r t) :=
  (theorem_3_2_15 d (mem_ball_self hr)).trans (p070_l03 hr)
abbrev CircularMean := @exercise_3_2_24

theorem exercise_3_2_25 (hr : 0 < r) (d : DifferentiableOn ℂ f (closedBall p r)) :
    f p = ((π:ℂ)*r^2)⁻¹ * ∫ ρ in (0:ℝ)..r, ∫ θ in (0:ℝ)..2*π,
      (ρ : ℂ) * f (circleMap p ρ θ) := by
  have a : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have b : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (∫ ρ in (0:ℝ)..r, ∫ θ in (0:ℝ)..2*π, (ρ:ℂ)*f (circleMap p ρ θ)) =
      ∫ ρ in (0:ℝ)..r, (ρ:ℂ)*(2*π*f p) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro ρ hρ
    have eq := exercise_3_2_24 hρ.1 (d.mono (closedBall_subset_closedBall hρ.2.le))
    dsimp only
    rw [intervalIntegral.integral_const_mul, (inv_mul_eq_iff_eq_mul₀
      (mul_ne_zero two_ne_zero a)).mp eq.symm]
  rw [e,intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,integral_id]
  push_cast; field_simp; ring
abbrev PolarAreaMean := @exercise_3_2_25

def numerator (z : ℂ) := Complex.cos (z^2) + z
def pole : ℂ := Real.sqrt π
def quotient (z : ℂ) := numerator z / (z*(z-pole))

private lemma poleRange : 1 < ‖pole‖ ∧ ‖pole‖ < 2 := by
  simp only [pole,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor <;> nlinarith [Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg π,
    Real.pi_gt_three,Real.pi_lt_four]
private lemma pole_ne : pole ≠ 0 := norm_pos_iff.mp (lt_trans one_pos poleRange.1)
private lemma numD : Differentiable ℂ numerator := by unfold numerator; fun_prop

theorem exercise_3_2_26_a : circleIntegral quotient 0 1 = -τ / pole := by
  have d : DifferentiableOn ℂ (fun z => numerator z / (z-pole)) (closedBall 0 1) := by
    apply numD.differentiableOn.div (by fun_prop)
    intro z hz
    exact sub_ne_zero.mpr fun e => poleRange.1.not_ge (e ▸ mem_closedBall_zero_iff.mp hz)
  have q := d.circleIntegral_sub_inv_smul (mem_ball_self one_pos)
  simp only [smul_eq_mul,sub_zero] at q
  have e : quotient = fun z => z⁻¹ * (numerator z / (z-pole)) := by
    funext z
    simp only [quotient,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e,q]
  simp [numerator,τ,div_eq_mul_inv]
abbrev OnlyOriginInside := exercise_3_2_26_a

theorem p070_l76 (z : ℂ) (n : z ≠ 0) (e : z ≠ pole) :
    quotient z = pole⁻¹*(numerator z / (z-pole) - numerator z / (z-0)) := by
  unfold quotient; field_simp [pole_ne,sub_ne_zero.mpr e]; ring
abbrev TwoPoleDecomposition := p070_l76

private theorem both (a : (0:ℂ) ∈ ball p r) (b : pole ∈ ball p r) :
    circleIntegral quotient p r = τ * (1-2/pole) := by
  have hr := pos_of_mem_ball a
  have N {w : ℂ} (h : w ∈ ball p r) : ∀ z ∈ sphere p r, z ≠ w :=
    fun z hz e => (mem_ball.mp h).ne (e ▸ mem_sphere.mp hz)
  have J {w : ℂ} (h : w ∈ ball p r) :
      CircleIntegrable (fun z => numerator z / (z-w)) p r :=
    (numD.continuous.continuousOn.div (by fun_prop)
      (fun z hz => sub_ne_zero.mpr (N h z hz))).circleIntegrable hr.le
  have E {w : ℂ} (h : w ∈ ball p r) : (∮ z in C(p,r), numerator z / (z-w)) = τ*numerator w :=
    circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty h
      numD.continuous.continuousOn (fun z _ => numD z)
  rw [circleIntegral.integral_congr hr.le (fun z hz => p070_l76 z (N a z hz) (N b z hz)),
    circleIntegral.integral_const_mul, circleIntegral.integral_sub (J b) (J a), E b, E a]
  have q : pole^2 = (π:ℂ) := by unfold pole; exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  simp [numerator,q]; field_simp [pole_ne]; ring

theorem exercise_3_2_26_b : circleIntegral quotient 0 2 = τ * (1-2/pole) :=
  both (mem_ball_self two_pos) (mem_ball_zero_iff.mpr poleRange.2)
abbrev BothPolesInside := exercise_3_2_26_b

theorem exercise_3_2_26_c : -circleIntegral quotient (I+1) 5 = -τ * (1-2/pole) := by
  have h : ‖I+1‖ ≤ 2 := by simpa [one_add_one_eq_two] using norm_add_le I (1:ℂ)
  rw [both (by rw [mem_ball,dist_zero_left]; linarith)
    (by rw [mem_ball,dist_eq_norm]; linarith [norm_sub_le pole (I+1),poleRange.2])]
  ring
abbrev ClockwiseTwoPoles := exercise_3_2_26_c

def taylor (f : ℂ → ℂ) (p : ℂ) (n : ℕ) := iteratedDeriv n f p / (n.factorial : ℂ)

theorem theorem_3_3_1 (d : DifferentiableOn ℂ f (ball p R)) :
    (∀ z ∈ ball p R, HasSum (fun n => taylor f p n * (z-p)^n) (f z)) ∧
    ∀ r : ℝ, 0 < r → r < R → ∀ n : ℕ, taylor f p n =
      τ⁻¹ * ∮ w in C(p,r), f w / (w-p)^(n+1) := by
  constructor
  · intro z hz
    simpa [taylor,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball d hz
  intro r hr h n
  have e := (d.mono (closedBall_subset_ball h)).circleIntegral_one_div_sub_center_pow_smul hr n
  have v : (∮ w in C(p,r), f w / (w-p)^(n+1)) = τ / n.factorial * iteratedDeriv n f p := by
    simpa only [τ,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using e
  rw [v,taylor]; field_simp [tau_ne]

abbrev FullDiscTaylor := @theorem_3_3_1

theorem p071_l40 (hz : z ∈ ball p r) (hw : w ∈ sphere p r) :
    HasSum (fun n : ℕ => ((z-p)/(w-p))^n) ((w-p)/(w-z)) := by
  rw [mem_ball,dist_eq_norm] at hz
  rw [mem_sphere,dist_eq_norm] at hw
  have e := lt_of_le_of_lt (norm_nonneg _) hz
  have h : w-p ≠ 0 := norm_pos_iff.mp (hw.symm ▸ e)
  have l : w-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; linarith)
  convert! hasSum_geometric_of_norm_lt_one
    (show ‖(z-p)/(w-p)‖ < 1 by rw [norm_div,hw,div_lt_one e]; exact hz) using 1
  rw [show 1 - (z-p)/(w-p) = (w-z)/(w-p) by field_simp; ring,inv_div]
abbrev ExpandCauchyKernel := @p071_l40

theorem p072_l86 {S : ℝ≥0∞} (d : DifferentiableOn ℂ f (Disk p S)) :
    S ≤ Radius (taylor f p) := by
  apply allInside
  intro z hz
  rw [disk_eq] at d hz
  refine ⟨f z,?_⟩
  unfold OrderedSum p041_l11 Term p041_l06
  simpa [taylor,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    using (Complex.hasSum_taylorSeries_on_eball d hz).tendsto_sum_nat
abbrev InscribedRadius := @p072_l86

theorem corollary_3_3_2 (o : IsOpen U) : Holomorphic f U ↔ Chapter02.Analytic f U :=
  (Chapter02.p046_l04 o).symm
abbrev HolomorphicAnalytic := @corollary_3_3_2

theorem theorem_3_3_3 (o : IsOpen U) (h : Holomorphic f U) (k : ℕ) :
    Holomorphic (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (p027_l15 o).mpr (((p027_l15 o).mp ih).deriv o)
abbrev HolomorphicDerivatives := @theorem_3_3_3

theorem exercise_3_3_7 (g : ℂ → ℂ)
    (h : ∀ z ∈ ball (0:ℂ) 1, ∃ c, Tendsto (fun w => (g (z+w)-g z) / conj w)
      (𝓝[≠] 0) (𝓝 c)) :
    ∃ c : ℕ → ℂ, ∀ z ∈ ball (0:ℂ) 1, HasSum (fun n => c n * conj z ^ n) (g z) := by
  let F := fun z => conj (g z)
  have d : Holomorphic F (ball 0 1) := by
    intro z hz
    obtain ⟨c,k⟩ := h z hz
    apply HasDerivAt.differentiableAt (f' := conj c)
    rw [p027_l05]
    simpa [F,Function.comp_def,map_div₀] using continuous_conj.continuousAt.tendsto.comp k
  refine ⟨fun n => conj (taylor F 0 n),fun z hz => ?_⟩
  have S := (theorem_3_3_1 ((p027_l15 isOpen_ball).mp d)).1 z hz
  simpa [F,Function.comp_def] using S.map (starRingEnd ℂ) continuous_conj
abbrev ConjugateExpansion := exercise_3_3_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
