import Trench.IntroductionToRealAnalysis.Chapter03.TwoTails
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {f g : ℝ → ℝ} {p c : ℝ}

def PositiveRay (f : ℝ → ℝ) := ∃ L, SplitLimit f (Ioi 0) (𝓝[>] 0) atTop 1 L

theorem ray_scale (H : LocalOn f (Ioi 0)) (e : c ≠ 0) :
    PositiveRay (fun x => c*f x) ↔ PositiveRay f := by
  have S {f : ℝ → ℝ} {c : ℝ} : PositiveRay f → PositiveRay (fun x => c*f x) := by
    rintro ⟨_,_,I,L,M,h,k,_⟩
    refine ⟨_,mem_Ioi.mpr zero_lt_one,fun _ hx _ hy l => ((I _ hx _ hy l).scale _).1,
      _,_,(h.const_mul c).congr' ?_,(k.const_mul c).congr' ?_,rfl⟩
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
      exact ((I _ (mem_Ioi.mpr hx.1) _ (mem_Ioi.mpr zero_lt_one) hx.2).scale c).2.symm
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact ((I _ (mem_Ioi.mpr zero_lt_one) _ (mem_Ioi.mpr (zero_lt_one.trans_le hx)) hx).scale c).2.symm
  exact ⟨fun t => by simpa only [inv_mul_cancel_left₀ e] using S (c := c⁻¹) t,S⟩

theorem sine_origin (p : ℝ) :
    (Origin (fun t => sin t*kernel p t) 1 ↔ p < 2) ∧
    (Origin (fun t => |sin t*kernel p t|) 1 ↔ p < 2) := by
  have H : LocalOn (fun t => sin t*kernel p t) (Ioc 0 (π/2)) := fun _ X _ Y e =>
    (lemma_5_2_7 e continuous_sin.continuousOn).mul (power_local _ _ X.1 _ Y.1 e)
  have M : (1:ℝ) ≤ π/2 := by linarith [pi_gt_three]
  have U := exercise_3_4_9_a p
  simp only [div_eq_mul_inv] at U
  have V : Origin (fun t => sin t*kernel p t) 1 ↔ p < 2 := by
    rw [← move_origin zero_lt_one M H]; simpa [kernel,div_eq_mul_inv] using U
  refine ⟨V,?_⟩
  have W : EqOn (fun t => |sin t*kernel p t|) (fun t => sin t*kernel p t) (Ioc 0 1) :=
    fun x hx => abs_of_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1.le
      (hx.2.trans (by linarith [pi_gt_three]))) (positive_kernel _ hx.1).le)
  rw [← V]
  exact exists_congr fun _ => origin_ends.symm.trans
    ((ends_congr W ⟨zero_lt_one,le_rfl⟩ ordConnected_Ioc).trans origin_ends)

private theorem wave_power_change (n : p ≠ 0) (C : Continuous f) :
    PositiveRay (fun x => f (x^p)) ↔ PositiveRay (fun x => f x*kernel (1-p⁻¹) x) := by
  let s := Ioi (0:ℝ)
  let v := fun t : ℝ => t^p⁻¹
  let d := fun t : ℝ => p⁻¹*t^(p⁻¹-1)
  have H : LocalOn (fun x => f (x^p)) s := local_cont ordConnected_Ioi
    (fun x hx => (C.continuousAt.comp (continuousAt_rpow_const _ _ (.inl (ne_of_gt hx)))).continuousWithinAt)
  have J : LocalOn (fun t => f t*kernel (1-p⁻¹) t) s :=
    fun _ X _ Y e => (lemma_5_2_7 e C.continuousOn).mul (power_local _ _ X _ Y e)
  have D : DerivativesOn v d s :=
    fun _ hx => (hasDerivAt_rpow_const (.inl (ne_of_gt hx))).hasDerivWithinAt
  have I : LocalOn d s := local_cont ordConnected_Ioi
    (fun _ hx => (continuousAt_const.mul
      (continuousAt_rpow_const _ _ (.inl (ne_of_gt hx)))).continuousWithinAt)
  have M : MonotoneOn v s ∨ AntitoneOn v s := by
    rcases lt_or_gt_of_ne n with h|h
    · right
      intro x hx y hy l
      simp only [v,rpow_def_of_pos (show 0 < x from hx),rpow_def_of_pos (show 0 < y from hy)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right (log_le_log hx l) (inv_lt_zero.mpr h).le)
    exact .inl fun _ hx _ _ e => rpow_le_rpow (le_of_lt hx) e (inv_pos.mpr h).le
  have A : MapsTo v s s := fun _ hx => rpow_pos_of_pos hx _
  have B : SurjOn v s s := by
    intro y hy
    exact ⟨y^p,rpow_pos_of_pos hy _,by
      unfold v; rw [← rpow_mul (le_of_lt hy),mul_inv_cancel₀ n,rpow_one]⟩
  have E : EqOn (fun x => f (v x^p)*|d x|)
      (fun x => |p⁻¹| * (f x*kernel (1-p⁻¹) x)) s := by
    intro x hx
    have e : 0 < x := hx
    dsimp only [v,d,kernel]
    rw [← rpow_mul e.le,inv_mul_cancel₀ n,rpow_one,abs_mul,abs_of_pos (rpow_pos_of_pos e _),
      show p⁻¹-1 = -(1-p⁻¹) by ring,rpow_neg e.le,one_div]
    ring
  rw [← ray_scale J (abs_ne_zero.mpr (inv_ne_zero n))]
  apply exists_congr
  intro L
  rw [← positive_ends,← positive_ends,← ends_congr E (mem_Ioi.mpr zero_lt_one) ordConnected_Ioi,
    theorem_3_4_13 ordConnected_Ioi H D I M A B (mem_Ioi.mpr zero_lt_one),show v 1 = 1 by simp [v]]

theorem exercise_3_4_25_e (p : ℝ) :
    let f := fun x : ℝ => sin (x^p)
    (PositiveRay (fun x => |f x|) ↔ p < -1) ∧
    (PositiveRay f ∧ ¬ PositiveRay (fun x => |f x|) ↔ 1 < p) := by
  intro f
  by_cases n : p = 0
  · subst p
    have h := sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [pi_gt_three])
    have N : ¬ PositiveRay (fun _ => sin 1) := by
      rintro ⟨_,_,_,_,L,_,k,_⟩
      apply not_tendsto_nhds_of_tendsto_atTop _ L k
      apply tendsto_atTop.mpr
      intro M
      filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (M/sin 1+1)] with x hx v
      rw [(example_5_1_11 hx _).2,mul_comm]
      exact (div_le_iff₀ h).mp (by linarith)
    norm_num [f,abs_of_pos h,N]
  let r := 1-p⁻¹
  have H : LocalOn (fun t => sin t*kernel r t) (Ioi 0) :=
    fun _ X _ Y e => (lemma_5_2_7 e continuous_sin.continuousOn).mul (power_local _ _ X _ Y e)
  have J : PositiveRay f ↔ r < 2 ∧ 0 < r :=
    (wave_power_change n continuous_sin).trans ((both H).trans
      (and_congr (sine_origin r).1 (example_3_4_14 r).1))
  have K : PositiveRay (fun x => |f x|) ↔ r < 2 ∧ 1 < r := by
    rw [show (fun x => |f x|) = (fun x : ℝ => |sin (x^p)|) from rfl,
      wave_power_change n continuous_sin.abs]
    have E : EqOn (fun t => |sin t| * kernel r t) (fun t => |sin t*kernel r t|) (Ioi 0) :=
      fun t ht => by dsimp only; rw [abs_mul,abs_of_pos (positive_kernel _ ht)]
    have W : PositiveRay (fun t => |sin t| * kernel r t) ↔ PositiveRay (fun t => |sin t*kernel r t|) :=
      exists_congr fun _ => positive_ends.symm.trans
        ((ends_congr E (mem_Ioi.mpr zero_lt_one) ordConnected_Ioi).trans positive_ends)
    have R := example_3_4_13 r
    rw [Absolute,definition_3_4_8,and_iff_right (show LocalOn (fun t => sin t*kernel r t) (Ici 1)
      from fun _ X _ Y e => H _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e)] at R
    exact W.trans ((both (local_abs H)).trans (and_congr (sine_origin r).2 R))
  rw [K,J]
  have m := mul_inv_cancel₀ n
  unfold r
  rcases lt_or_gt_of_ne n with h|h
  · have i := inv_lt_zero.mpr h
    have E : 1-p⁻¹ < 2 ↔ p < -1 := by
      constructor
      · intro k; nlinarith [mul_neg_of_neg_of_pos h (show 0 < p⁻¹+1 by linarith)]
      intro k; nlinarith [mul_pos_of_neg_of_neg (show p+1 < 0 by linarith) i]
    simp [E,show 1 < 1-p⁻¹ by linarith,show 0 < 1-p⁻¹ by linarith,show ¬ 1 < p by linarith]
  have i := inv_pos.mpr h
  have E : 0 < 1-p⁻¹ ↔ 1 < p := by
    constructor
    · intro k; nlinarith [mul_pos h k]
    intro k; nlinarith [mul_pos (sub_pos.mpr k) i]
  simp [E,show 1-p⁻¹ < 2 by linarith,show ¬ 1 < 1-p⁻¹ by linarith,show ¬ p < -1 by linarith]
abbrev PowerPhaseBothDirections := exercise_3_4_25_e -- 179:35-38

theorem example_3_4_16 :
    Conv (fun x : ℝ => sin (x^2)) 0 atTop ∧
    ∀ L, EndsAt (fun x : ℝ => sin (x^2)) (Ioi 0) 1 L ↔
      EndsAt (fun x => sin x*(1/(2*√x))) (Ioi 0) 1 L := by
  have J : PositiveRay (fun x : ℝ => sin (x^2)) := by
    simpa only [rpow_two] using ((exercise_3_4_25_e 2).2.mpr one_lt_two).1
  have C : Continuous (fun x : ℝ => sin (x^2)) := by fun_prop
  have I := local_cont (ordConnected_Ioi (a := (0:ℝ))) C.continuousOn
  refine ⟨(shift_tail (local_cont ordConnected_Ici C.continuousOn)
    (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr zero_le_one) (Ici_mem_atTop 0)).mpr ((both I).mp J).2,fun L => ?_⟩
  have B : SurjOn sqrt (Ioi 0) (Ioi 0) := fun x hx =>
    ⟨x^2,pow_pos (show 0 < x from hx) 2,sqrt_sq (le_of_lt hx)⟩
  have D : DerivativesOn sqrt (fun x => 1/(2*√x)) (Ioi 0) :=
    fun _ hx => (hasDerivAt_sqrt (ne_of_gt hx)).hasDerivWithinAt
  have W := theorem_3_4_13 (a := 1) (L := L) ordConnected_Ioi I D
    (local_cont ordConnected_Ioi (by
      intro x hx; have h := sqrt_pos.mpr (show 0 < x from hx); fun_prop (disch := positivity)))
    (.inl fun _ _ _ _ e => sqrt_le_sqrt e) (fun _ hx => sqrt_pos.mpr hx) B (mem_Ioi.mpr zero_lt_one)
  rw [sqrt_one] at W
  exact W.symm.trans (ends_congr (fun x hx => by
    rw [sq_sqrt (le_of_lt hx),abs_of_nonneg (by positivity)]) (mem_Ioi.mpr zero_lt_one) ordConnected_Ioi)
abbrev FresnelIntegralThroughOpenSquareRootChange := example_3_4_16 -- 175:9-25

theorem p175_l14_counterexample : ¬ ∃ d, HasDerivWithinAt sqrt d (Ici 0) 0 := by
  rintro ⟨d,h⟩
  have k : HasDerivWithinAt id (d*sqrt 0+sqrt 0*d) (Ici 0) 0 := by
    apply (h.mul h).congr
    · intro x hx; exact (mul_self_sqrt hx).symm
    simp
  have u := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  have w := (k.derivWithin u).symm.trans ((hasDerivAt_id (0:ℝ)).hasDerivWithinAt.derivWithin u)
  norm_num at w
abbrev SquareRootHasNoFiniteInwardSlope := p175_l14_counterexample -- 175:13-16

theorem p173_l45 : ∃ g : ℝ → ℝ, Continuous g ∧ Conv g 0 atTop ∧
    ¬ Tendsto g atTop (𝓝 0) := by
  refine ⟨fun x => sin (x^2),by fun_prop,example_3_4_16.1,fun k => ?_⟩
  obtain ⟨b,h⟩ := mem_atTop_sets.mp (k.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))
  obtain ⟨y,hy,Y⟩ := Chapter02.sineRepeats 1 (by norm_num) (Ici (b^2)) (Ici_mem_atTop _)
  have t : b ≤ √y := (le_abs_self _).trans ((sqrt_sq_eq_abs b).symm.le.trans (sqrt_le_sqrt hy))
  have p := h (√y) t
  change sin (√y ^ 2) < 1 at p
  rw [sq_sqrt ((sq_nonneg b).trans hy),Y] at p
  exact (lt_irrefl _ p)
abbrev ConvergentIntegralNeedNotHaveVanishingIntegrand := p173_l45 -- 173:44-46

end Trench.IntroductionToRealAnalysis.Chapter03
