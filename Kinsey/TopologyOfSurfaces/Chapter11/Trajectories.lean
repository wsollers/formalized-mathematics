import Kinsey.TopologyOfSurfaces.Chapter11.Fields
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set Filter Real
open scoped Topology
noncomputable section

-- C¹ at the initial point added because of Errata Kinsey-027
theorem p228_l26_corrected {v : XY → XY} {γ δ : ℝ → XY}
    (hv : ContDiffAt ℝ 1 v (γ 0)) (h : γ 0 = δ 0)
    (hγ : ∀ᶠ t in 𝓝 0, HasDerivAt γ (v (γ t)) t)
    (hδ : ∀ᶠ t in 𝓝 0, HasDerivAt δ (v (δ t)) t) : γ =ᶠ[𝓝 0] δ := by
  obtain ⟨K, s, hs, hk⟩ := hv.exists_lipschitzOnWith
  have hs' : s ∈ 𝓝 (δ 0) := h ▸ hs
  exact ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
    (Eventually.of_forall fun _ => hk)
    (hγ.and (hγ.self_of_nhds.continuousAt.eventually hs))
    (hδ.and (hδ.self_of_nhds.continuousAt.eventually hs')) h
abbrev UniqueLocalTrajectory := @p228_l26_corrected

def Through (v : XY → XY) (a b : ℝ) (γ : ℝ → XY) (J : Set ℝ := univ) :=
  γ 0 = (a,b) ∧ J ∈ 𝓝 (0 : ℝ) ∧ γ ∈ Portrait v J

theorem figure_11_3 (a b : ℝ) : Through radial a b (fun t => (a*exp t,b*exp t)) := by
  refine ⟨by simp, univ_mem, fun t _ => ?_⟩
  exact ((hasDerivAt_exp t).const_mul a).prodMk ((hasDerivAt_exp t).const_mul b)
abbrev RadialRays := figure_11_3

theorem exercise_11_2_1 (a b : ℝ) : Through v1 a b (fun t => (a+t,b*exp t)) := by
  refine ⟨by simp, univ_mem, fun t _ => ?_⟩
  exact ((hasDerivAt_id' t).const_add a).prodMk ((hasDerivAt_exp t).const_mul b)
abbrev TranslatedExponentialCurves := exercise_11_2_1

theorem exercise_11_2_2 (a b : ℝ) : Through v2 a b (fun t => (a*exp t,b*exp (-t))) := by
  refine ⟨by simp, univ_mem, fun t _ => ?_⟩
  apply HasDerivAt.prodMk ((hasDerivAt_exp t).const_mul a)
  simpa [v2] using ((hasDerivAt_neg' t).exp.const_mul b)
abbrev AxialHyperbolas := exercise_11_2_2

theorem exercise_11_2_3 (a b : ℝ) : Through v3 a b
    (fun t => (a*cosh t + b*sinh t,b*cosh t + a*sinh t)) := by
  refine ⟨by simp, univ_mem, fun t _ => ?_⟩
  exact ((((hasDerivAt_cosh t).const_mul a).add
    ((hasDerivAt_sinh t).const_mul b)).congr_deriv (add_comm _ _)).prodMk
    ((((hasDerivAt_cosh t).const_mul b).add
    ((hasDerivAt_sinh t).const_mul a)).congr_deriv (add_comm _ _))
abbrev DiagonalHyperbolas := exercise_11_2_3

theorem exercise_11_2_4 (a b : ℝ) : Through v4 a b
    (fun t => (a*cos t + b*sin t,b*cos t - a*sin t)) := by
  refine ⟨by simp, univ_mem, fun t _ => ?_⟩
  unfold v4
  exact ((((hasDerivAt_cos t).const_mul a).add
    ((hasDerivAt_sin t).const_mul b)).congr_deriv (by dsimp; ring)).prodMk
    ((((hasDerivAt_cos t).const_mul b).sub
    ((hasDerivAt_sin t).const_mul a)).congr_deriv (by dsimp; ring))
abbrev ClockwiseCircles := exercise_11_2_4

theorem exercise_11_2_5 (a b : ℝ) : Through v5 a b
    (fun t => (a*exp (4*t),b*exp t)) := by
  refine ⟨by simp, univ_mem, fun t _ => ?_⟩
  unfold v5
  exact ((((hasDerivAt_id' t).const_mul 4).exp.const_mul a).congr_deriv
    (by dsimp; ring)).prodMk ((hasDerivAt_exp t).const_mul b)
abbrev QuarticTrajectories := exercise_11_2_5

def denominator (a t : ℝ) := cosh t + a*sinh t
def numerator (a t : ℝ) := sinh t + a*cosh t
def logistic (a t : ℝ) := numerator a t / denominator a t

lemma denominator_deriv (a t : ℝ) : HasDerivAt (denominator a) (numerator a t) t :=
  (hasDerivAt_cosh t).add ((hasDerivAt_sinh t).const_mul a)

lemma logistic_deriv (a t : ℝ) (ht : 0 < denominator a t) :
    HasDerivAt (logistic a) (1 - logistic a t ^ 2) t := by
  have hn : HasDerivAt (numerator a) (denominator a t) t :=
    (hasDerivAt_sinh t).add ((hasDerivAt_cosh t).const_mul a)
  apply (hn.div (denominator_deriv a t) ht.ne').congr_deriv
  unfold logistic
  field_simp
  <;> ring

theorem exercise_11_2_6 (a b : ℝ) : Through v6 a b
    (fun t => (logistic a (-t),b*exp t)) {t | 0 < denominator a (-t)} := by
  refine ⟨by simp [logistic,numerator,denominator],
    (isOpen_lt continuous_const (by unfold denominator; fun_prop)).mem_nhds
      (by simp [denominator]), fun t ht => ?_⟩
  have hx : HasDerivAt (fun s => logistic a (-s)) ((logistic a (-t))^2 - 1) t :=
    ((logistic_deriv a (-t) ht).comp t (hasDerivAt_neg' t)).congr_deriv (by ring)
  exact hx.prodMk ((hasDerivAt_exp t).const_mul b)
abbrev RiccatiAndExponential := exercise_11_2_6

-- First component has the opposite sign because of Errata Kinsey-028.
theorem figure_11_4_corrected (a b : ℝ) : Through terrain a b
    (fun t => (logistic a t,b*denominator a t ^ 2)) {t | 0 < denominator a t} := by
  refine ⟨by simp [logistic,numerator,denominator],
    (isOpen_lt continuous_const (by unfold denominator; fun_prop)).mem_nhds
      (by simp [denominator]), fun t ht => ?_⟩
  apply HasDerivAt.prodMk (logistic_deriv a t ht)
  apply (((denominator_deriv a t).pow 2).const_mul b).congr_deriv
  change 0 < denominator a t at ht
  simp only [terrain, logistic]
  field_simp
  <;> ring
abbrev TerrainTrajectories := figure_11_4_corrected

theorem figure_11_4_counterexample : terrain 0 ≠
    (fun p : XY => (p.1^2 - 1, 2*p.1*p.2)) 0 := by
  norm_num [terrain]
abbrev ReversedFirstComponent := figure_11_4_counterexample

private lemma velocity_components {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => (γ s).1) v.1 t ∧ HasDerivAt (fun s => (γ s).2) v.2 t := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h
  exact ⟨h₁, h₂⟩

/-- The invariant and the orientation on each side of the two nullclines. -/
lemma cubic_dir {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (y t^2 - x t^2) t) (hy : HasDerivAt y (2*x t*y t) t) :
    HasDerivAt (fun s => y s^3/3 - x s^2*y s) 0 t ∧
    (0 < deriv x t ↔ |x t| < |y t|) ∧ (0 < deriv y t ↔ 0 < x t*y t) := by
  refine ⟨(((hy.fun_pow 3).div_const 3).sub ((hx.fun_pow 2).mul hy)).congr_deriv (by ring), ?_⟩
  rw [hx.deriv,hy.deriv, sub_pos, sq_lt_sq]
  exact ⟨Iff.rfl, by constructor <;> intro h <;> linarith⟩

theorem exercise_11_2_7 (a b : ℝ) : ∃ (x y : ℝ → ℝ) (J : Set ℝ),
    Through v7 a b (fun t => (x t,y t)) J ∧ ∀ t ∈ J,
    y t^3/3 - x t^2*y t = b^3/3 - a^2*b ∧
    (0 < deriv x t ↔ |x t| < |y t|) ∧ (0 < deriv y t ↔ 0 < x t*y t) := by
  obtain ⟨γ,hγ,ε,hε,h⟩ := p228_l26_local (v := v7) (p := (a,b))
    (by unfold v7; fun_prop)
  let J := Ioo (0-ε) (0+ε)
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith,by linarith⟩
  let F (t : ℝ) := (γ t).2^3/3 - (γ t).1^2*(γ t).2
  have H (t : ℝ) (ht : t ∈ J) := cubic_dir (x := fun t => (γ t).1) (y := fun t => (γ t).2)
    (t := t) (velocity_components (h t ht)).1 (velocity_components (h t ht)).2
  refine ⟨fun t => (γ t).1,fun t => (γ t).2,J,
    ⟨hγ,isOpen_Ioo.mem_nhds hzero,h⟩,fun t ht => ⟨?_,(H t ht).2⟩⟩
  have hc : F t = F 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (H t ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (H t ht).1.deriv) ht hzero
  simpa [F,hγ] using hc
abbrev DirectedCubicLevels := exercise_11_2_7

/-- A linear system for the numerator and denominator of the Riccati coordinate. -/
theorem exercise_11_2_8 (a b : ℝ) :
    (∃ (u f g : ℝ → ℝ) (J : Set ℝ),
      Through v8 a b (fun t => (u t,g t/f t)) J ∧
        ∀ t ∈ J, 0 < f t ∧ HasDerivAt f (g t) t ∧ HasDerivAt g (u t^2*f t) t) ∧
    ∀ x y : ℝ, (0 < (v8 (x,y)).2 ↔ |y| < |x|) ∧
      ((v8 (x,y)).2 = 0 ↔ y = x ∨ y = -x) := by
  let A (p : ℝ × XY) := (p.1,p.2.2,p.1^2*p.2.1)
  obtain ⟨γ,hγ,ε,hε,h⟩ := p228_l26_local (v := A) (p := (a,1,b)) (by unfold A; fun_prop)
  let u (t : ℝ) := (γ t).1
  let f (t : ℝ) := (γ t).2.1
  let g (t : ℝ) := (γ t).2.2
  let K := Ioo (0-ε) (0+ε)
  have hzero : (0 : ℝ) ∈ K := ⟨by linarith,by linarith⟩
  have df (t) (ht : t ∈ K) : HasDerivAt f (g t) t :=
    (velocity_components (velocity_components (h t ht)).2).1
  have dg (t) (ht : t ∈ K) : HasDerivAt g (u t^2*f t) t :=
    (velocity_components (velocity_components (h t ht)).2).2
  have hs : {t | 0 < f t} ∈ 𝓝 (0:ℝ) :=
    (df 0 hzero).continuousAt (Ioi_mem_nhds (show 0 < f 0 by simp [f,hγ]))
  refine ⟨⟨u,f,g,K ∩ {t | 0 < f t},⟨by simp [u,f,g,hγ],
    inter_mem (isOpen_Ioo.mem_nhds hzero) hs,fun t ht => ?_⟩,
    fun t ht => ⟨ht.2,df t ht.1,dg t ht.1⟩⟩,fun x y => ?_⟩
  · have hp : 0 < f t := ht.2
    have du : HasDerivAt u (u t) t := (velocity_components (h t ht.1)).1
    apply HasDerivAt.prodMk du
    apply ((dg t ht.1).div (df t ht.1) hp.ne').congr_deriv
    simp only [v8]; field_simp <;> ring
  · simp only [v8, sub_pos, sq_lt_sq, sub_eq_zero]
    exact ⟨trivial, eq_comm.trans sq_eq_sq_iff_eq_or_eq_neg⟩
abbrev LinearizedQuadraticPortrait := @exercise_11_2_8

end
end Kinsey.TopologyOfSurfaces.Chapter11
