import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Approximation
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Metric Filter Chapter02
open scoped ENNReal Topology ComplexConjugate
variable {f : ℂ → ℂ} {p q : ℂ} {r : ℝ}

private lemma onBall (d : DifferentiableOn ℂ f (ball p r)) :
    Expands f (taylor f p) p (ENNReal.ofReal r) := by
  intro w hw
  rw [diskReal] at hw
  exact ((theorem_3_3_1 d).1 w hw).tendsto_sum_nat

private lemma poleRadius (d : Differentiable ℂ f) (v : f q = 0)
    (n : ∀ z ∈ ball p (dist q p), f z ≠ 0) (a : p ≠ q) :
    Radius (taylor (fun z => (f z)⁻¹) p) = ENNReal.ofReal (dist q p) := by
  let c := taylor (fun z => (f z)⁻¹) p
  have D : DifferentiableOn ℂ (fun z => (f z)⁻¹) (ball p (dist q p)) :=
    d.differentiableOn.inv n
  refine le_antisymm (le_of_not_gt fun k => ?_) (diskLower D)
  have h : 0 < dist q p := dist_pos.mpr a.symm
  have t := expValue (a := c) p (le_refl (Radius c))
  have u : 0 < Radius c := (ENNReal.ofReal_pos.mpr h).trans k
  have A := (scalarAnalytic (diskOpen _ _)).mp (remark_2_4_5 t u)
  have eq : (fun z => f z * value c p z) =ᶠ[𝓝 p] (fun _ => 1) := by
    filter_upwards [ball_mem_nhds p h] with z hz
    have hz' : z ∈ Disk p (ENNReal.ofReal (dist q p)) := by rwa [diskReal]
    have b : z ∈ Disk p (Radius c) := lt_trans hz' k
    rw [tendsto_nhds_unique (t z b) (onBall D z hz'),mul_inv_cancel₀ (n z hz)]
  have H := ((d.differentiableOn.analyticOnNhd (diskOpen p (Radius c))).mul A).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1:ℂ)))
      (by rw [disk_eq]; exact isPreconnected_eball) (center p u) eq
  have K : q ∈ Disk p (Radius c) := by
    change ‖q-p‖ₑ < _
    rw [← ofReal_norm_eq_enorm,← dist_eq_norm]; exact k
  simpa [v] using H K

def innerFactor (z : ℂ) := exp (z^7) * sin (cos (exp z / (z^2-25)))
def nestedExp (z : ℂ) := innerFactor z * exp (z/(z+4))

private lemma innerRegular (z : ℂ) (hz : ‖z‖ < 5) : DifferentiableAt ℂ innerFactor z := by
  have v : z^2-25 ≠ 0 := by
    intro e
    have t := congrArg norm (sub_eq_zero.mp e)
    rw [norm_pow] at t
    norm_num at t
    nlinarith [norm_nonneg z]
  unfold innerFactor
  fun_prop (disch := exact v)

private lemma innerNonzero : innerFactor (-4) ≠ 0 := by
  apply mul_ne_zero (exp_ne_zero _)
  let t := Real.exp (-4) / ((-4:ℝ)^2-25)
  have p := Real.exp_pos (-4)
  have q : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have k : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo (by
    unfold t; norm_num; constructor <;> linarith [Real.pi_gt_three])
  have s := Real.sin_pos_of_pos_of_lt_pi k
    ((Real.cos_le_one t).trans_lt (by linarith [Real.pi_gt_three]))
  simpa [t,ofReal_sin,ofReal_cos,ofReal_exp] using ofReal_ne_zero.mpr s.ne'

-- Spiral approaches inside the open disc with two distinct limiting values.
private lemma approaching (q : ℝ) (hq : 1 ≤ q) :
    ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 (-4)) ∧
      ∀ n, z n ∈ ball 0 4 ∧ nestedExp (z n) = innerFactor (z n) * exp (1-q) := by
  let D := fun n : ℕ => (q:ℂ) + n*(2*Real.pi*I)
  have r (n) : (D n).re = q := by simp [D]
  have i (n) : (D n).im = n*(2*Real.pi) := by simp [D]
  have v (n) : D n ≠ 0 := by
    intro h; have e := r n; rw [h,zero_re] at e; linarith
  have t : Tendsto D atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    · intro n
      have b := im_le_norm (D n)
      rw [i] at b
      nlinarith [Real.pi_gt_three,show 0 ≤ (n:ℝ) by positivity]
    exact tendsto_natCast_atTop_atTop
  let z := fun n => 4 / D n - 4
  refine ⟨z,by simpa [z,div_eq_mul_inv,Function.comp_def] using
    (((tendsto_inv₀_cobounded.comp t).const_mul (4:ℂ)).sub_const 4),fun n => ?_⟩
  have E : z n = 4*(1-D n)/D n := by unfold z; field_simp [v n]
  constructor
  · have e : ‖1-D n‖ < ‖D n‖ := by
      have b : ‖1-D n‖^2 < ‖D n‖^2 := by
        simp [← normSq_eq_norm_sq,normSq_apply,r]; linarith
      nlinarith [norm_nonneg (D n),norm_nonneg (1-D n)]
    rw [mem_ball_zero_iff,E,norm_div,norm_mul,div_lt_iff₀ (norm_pos_iff.mpr (v n))]
    norm_num; linarith
  have H : z n/(z n+4) = 1-q - n*(2*Real.pi*I) := by
    rw [show z n+4 = 4/D n by unfold z; ring,E,div_div_div_cancel_right₀ (v n)]
    unfold D; ring
  rw [nestedExp,H,exp_sub,exp_nat_mul,exp_two_pi_mul_I,one_pow,div_one]

theorem exercise_3_3_2 : Radius (taylor nestedExp 0) = ENNReal.ofReal 4 := by
  have d : DifferentiableOn ℂ nestedExp (ball 0 4) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have v : z+4 ≠ 0 := by intro h; rw [eq_neg_of_add_eq_zero_left h] at hz; norm_num at hz
    exact ((innerRegular z (by linarith)).mul
      (show DifferentiableAt ℂ (fun w : ℂ => exp (w / (w + 4))) z by fun_prop (disch := exact v))).differentiableWithinAt
  refine le_antisymm (le_of_not_gt fun k => ?_) (diskLower d)
  let a := taylor nestedExp 0
  have E := expValue (a := a) 0 (le_refl (Radius a))
  have A := remark_2_4_5 E ((ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 4)).trans k)
  have p : (-4:ℂ) ∈ Disk 0 (Radius a) := by
    change ‖(-4:ℂ)-0‖ₑ < _
    rw [← ofReal_norm_eq_enorm]; norm_num; simpa [a] using k
  have e (q : ℝ) (hq : 1 ≤ q) : value a 0 (-4) = innerFactor (-4) * exp (1-q) := by
    obtain ⟨z,t,j⟩ := approaching q hq
    have l := (((scalarAnalytic (diskOpen _ _)).mp A _ p).continuousAt.tendsto.comp t)
    apply tendsto_nhds_unique l
    apply ((((innerRegular (-4) (by norm_num)).continuousAt.tendsto.comp t).mul_const
      (exp (1-q)))).congr'
    apply Eventually.of_forall
    intro n
    have h : z n ∈ Disk 0 (ENNReal.ofReal 4) := by rw [diskReal]; exact (j n).1
    exact (j n).2.symm.trans (tendsto_nhds_unique (onBall d _ h) (E _ (lt_trans h k)))
  have G := congrArg norm (mul_left_cancel₀ innerNonzero ((e 1 le_rfl).symm.trans (e 2 (by norm_num))))
  rw [norm_exp,norm_exp,Real.exp_injective.eq_iff] at G
  norm_num at G
abbrev EssentialSingularityRadius := exercise_3_3_2

theorem exercise_3_3_3 (a : ℝ) :
    ∃ c : ℕ → ℝ, Radius (fun n => (c n : ℂ)) = ENNReal.ofReal (Real.sqrt (1+a^2)) ∧
      ∀ x : ℝ, |x-a| < Real.sqrt (1+a^2) →
        HasSum (fun n => c n * (x-a)^n) (1/(1+x^2)) := by
  let F := fun z : ℂ => (1+z^2)⁻¹
  let c := taylor F (a:ℂ)
  let r := Real.sqrt (1+a^2)
  have s : dist I a = r := by rw [dist_eq_norm]; simp [r,norm_def,normSq_apply,sq,add_comm]
  have t : dist (-I) a = r := by rw [dist_eq_norm]; simp [r,norm_def,normSq_apply,sq,add_comm]
  have n (z : ℂ) (hz : z ∈ ball (a:ℂ) r) : 1+z^2 ≠ 0 := by
    intro v
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z^2 = I^2 by rw [I_sq]; linear_combination v)
      with h|h <;> subst z <;> simp [mem_ball,s,t] at hz
  have h : Radius c = ENNReal.ofReal r := by
    rw [← s]
    exact poleRadius (f := fun z => 1+z^2) (by fun_prop) (by simp [I_sq])
      (by rw [s]; exact n) (by intro e; simpa using congrArg im e)
  have d : DifferentiableOn ℂ F (ball a r) := (by fun_prop :
    DifferentiableOn ℂ (fun z => 1+z^2) (ball (a:ℂ) r)).inv n
  have B : Expands F c a (ENNReal.ofReal r) := onBall d
  have W : Expands F (fun n => conj (c n)) a (ENNReal.ofReal r) := by
    intro z hz
    have u : conj z ∈ Disk (a:ℂ) (ENNReal.ofReal r) := by
      rw [diskReal,mem_ball,dist_eq_norm,← conj_ofReal a,← map_sub,norm_conj]
      rwa [diskReal,mem_ball,dist_eq_norm] at hz
    simpa [OrderedSum,p041_l11,Function.comp_def,F,Term,p041_l06,map_inv₀] using
      (continuous_conj.continuousAt.tendsto.comp (B _ u))
  have p : 0 < ENNReal.ofReal r := by unfold r; positivity
  have e := p047_l61 B p W p EventuallyEq.rfl
  have j (k : ℕ) : ((c k).re : ℂ) = c k := by
    have v := congrFun e k
    have g := congrArg im v
    simp only [conj_im] at g
    apply Complex.ext <;> simp <;> linarith
  refine ⟨fun k => (c k).re,by simp only [j]; exact h,fun x hx => ?_⟩
  have u : (x:ℂ) ∈ ball (a:ℂ) r := by simpa [mem_ball,dist_eq_norm,← ofReal_sub] using hx
  apply Complex.hasSum_ofReal.mp
  simpa [F,c,one_div] using!
    (show HasSum (fun k => ((c k).re:ℂ)*((x:ℂ)-a)^k) (F x) by
      simp only [j]; exact (theorem_3_3_1 d).1 _ u)
abbrev RealRationalRadius := exercise_3_3_3

theorem exercise_3_3_4_b (hp : p ∈ ball (0:ℂ) 1) : ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F (ball 0 1) ∧ Radius (taylor F p) = ENNReal.ofReal (1-‖p‖) := by
  rw [mem_ball_zero_iff] at hp
  let q := exp (p.arg*I)
  have h : ‖q‖ = 1 := norm_exp_ofReal_mul_I _
  have v : dist q p = 1-‖p‖ := by
    rw [dist_eq_norm,show q-p = (1-(‖p‖:ℂ))*q by
      rw [sub_mul,one_mul,norm_mul_exp_arg_mul_I],norm_mul,h,mul_one,← ofReal_one,
      ← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hp)]
  have n (z) (hz : z ∈ ball (0:ℂ) 1) : z-q ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_ball_zero_iff.mp hz).ne (e ▸ h)
  refine ⟨fun z => (z-q)⁻¹,(differentiableOn_id.sub_const _).inv n,?_⟩
  rw [← v]
  exact poleRadius (f := fun z => z-q) (by fun_prop) (sub_self _)
    (fun z hz => sub_ne_zero.mpr fun e => (mem_ball.mp hz).ne (by rw [e]))
    (by intro e; exact hp.ne (e.symm ▸ h))
abbrev AttainedDiscRadius := @exercise_3_3_4_b

theorem exercise_3_3_5 (d : DifferentiableOn ℂ f (ball 0 1))
    (i : ∀ z ∈ ball (0:ℂ) 1, f z = f (I*z)) :
    ∃ g, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ) 1, f z = g (z^4) := by
  have b : Expands f (taylor f 0) 0 1 := by simpa using onBall d
  have v (z : ℂ) (hz : ‖z‖ < 1) : ‖I*z‖ < 1 := by simpa [norm_mul]
  obtain ⟨F,c,E,H⟩ := exercise_2_4_3 b (fun z hz =>
    (i _ (mem_ball_zero_iff.mpr hz)).trans (by simpa [← mul_assoc] using i _ (mem_ball_zero_iff.mpr (v z hz))))
  obtain ⟨g,a,A,G⟩ := exercise_2_4_3 E (by
    intro z hz
    have u : ‖sqrt z‖ < 1 := by
      have j := show ‖sqrt z‖^2 < 1 by rw [← norm_pow,rootSquare]; exact hz
      nlinarith
    simpa only [mul_pow,I_sq,neg_one_mul,rootSquare] using
      ((H _ u).symm.trans ((i _ (mem_ball_zero_iff.mpr u)).trans (H _ (v _ u)))))
  refine ⟨g,?_,fun z hz => ?_⟩
  · have h : Disk 0 1 = ball (0:ℂ) 1 := by simpa using diskReal 0 1
    rw [← h]; exact (p027_l15 (diskOpen _ _)).mp (proposition_2_4_2 A).1
  rw [mem_ball_zero_iff] at hz
  rw [H _ hz,G _ (by rw [norm_pow]; nlinarith [norm_nonneg z]),← pow_mul]
abbrev QuarterTurnFactorization := @exercise_3_3_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
