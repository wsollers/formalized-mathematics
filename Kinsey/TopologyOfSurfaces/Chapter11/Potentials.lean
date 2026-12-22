import Kinsey.TopologyOfSurfaces.Chapter11.Trajectories
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set
open scoped Topology
noncomputable section

def p229_l09 (F : XY → ℝ) (c : ℝ) := {p | F p = c}
abbrev Level := p229_l09

def p229_l17 (F : XY → ℝ) (p : XY) : XY :=
  (fderiv ℝ F p (0,1), -fderiv ℝ F p (1,0))
abbrev LevelField := p229_l17

def Induces (F : XY → ℝ) (v : XY → XY) :=
  Differentiable ℝ F ∧ LevelField F = v

lemma split_form (L : XY →L[ℝ] ℝ) (q : XY) :
    L q = q.1 * L (1,0) + q.2 * L (0,1) := by
  calc
    L q = L (q.1 • ((1,0):XY) + q.2 • ((0,1):XY)) := by
      congr 1; ext <;> simp
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

theorem p229_l14 {F : XY → ℝ} {γ : ℝ → XY} {t c : ℝ} {w : XY}
    (hF : DifferentiableAt ℝ F (γ t)) (hγ : HasDerivAt γ w t)
    (hc : ∀ᶠ s in 𝓝 t, γ s ∈ Level F c) :
    w.1 * fderiv ℝ F (γ t) (1,0) + w.2 * fderiv ℝ F (γ t) (0,1) = 0 := by
  rw [← split_form]
  exact (hF.hasFDerivAt.comp_hasDerivAt t hγ).unique
    ((hasDerivAt_const t c).congr_of_eventuallyEq hc)
abbrev DifferentialAlongLevel := @p229_l14

theorem p229_l16 {a b u w : ℝ} (h : u*a + w*b = 0) (hb : b ≠ 0) (hu : u ≠ 0) :
    w/u = -a/b := by
  rw [div_eq_div_iff hu hb]; nlinarith
abbrev RegularLevelSlope := @p229_l16

theorem p229_l20 (F : XY → ℝ) (p : XY) (_ : DifferentiableAt ℝ F p) :
    fderiv ℝ F p (LevelField F p) = 0 := by
  rw [split_form]; simp only [LevelField,p229_l17]; ring
abbrev LevelFieldIsTangent := p229_l20

theorem p229_l17_flow {F : XY → ℝ} {v : XY → XY} {γ : ℝ → XY} {J : Set ℝ}
    (h : Induces F v) (hγ : γ ∈ Portrait v J) (ho : IsOpen J) (hc : IsPreconnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : F (γ s) = F (γ t) := by
  obtain ⟨hf,rfl⟩ := h
  have H (r : ℝ) (hr : r ∈ J) : HasDerivAt (F ∘ γ) 0 r :=
    ((hf _).hasFDerivAt.comp_hasDerivAt r (hγ r hr)).congr_deriv (p229_l20 F _ (hf _))
  exact ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (H r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (H r hr).deriv) hs ht
abbrev TrajectoriesStayOnLevels := @p229_l17_flow

lemma dx {f : XY → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun r => f (r,y)) (fderiv ℝ f (x,y) (1,0)) x :=
  (hf (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

lemma dy {f : XY → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun r => f (x,r)) (fderiv ℝ f (x,y) (0,1)) y :=
  (hf (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

lemma build {F : XY → ℝ} {v : XY → XY} (hf : Differentiable ℝ F)
    (hx : ∀ x y, HasDerivAt (fun r => F (r,y)) (-(v (x,y)).2) x)
    (hy : ∀ x y, HasDerivAt (fun r => F (x,r)) (v (x,y)).1 y) : Induces F v := by
  refine ⟨hf, ?_⟩
  funext ⟨x,y⟩
  exact Prod.ext ((dy hf x y).unique (hy x y))
    (neg_eq_iff_eq_neg.mpr ((dx hf x y).unique (hx x y)))

def altitude (p : XY) := p.2 - p.2*p.1^2

theorem p229_l22 : Induces altitude terrain := by
  apply build (by unfold altitude; fun_prop)
  · intro x y
    exact (((hasDerivAt_id' x).pow 2).const_mul y).const_sub y |>.congr_deriv
      (by simp only [terrain]; ring)
  · intro x y
    exact ((hasDerivAt_id' y).sub ((hasDerivAt_id' y).mul_const (x^2))).congr_deriv
      (by simp [terrain])
abbrev HeightGeneratesTerrain := p229_l22

theorem figure_11_5 (x y k : ℝ) :
    ((x,y) ∈ Level altitude 0 ↔ y = 0 ∨ x = 1 ∨ x = -1) ∧
    (x^2 ≠ 1 → ((x,y) ∈ Level altitude k ↔ y = k/(1-x^2))) := by
  change (y-y*x^2 = 0 ↔ _) ∧ (_ → (y-y*x^2 = k ↔ _))
  rw [show y-y*x^2 = y*(1-x^2) by ring]
  constructor
  · rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1:ℝ)) (b := x^2)]
    exact or_congr Iff.rfl (by simpa using (sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := (1:ℝ))))
  · intro h; rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h))]
abbrev TerrainLevels := figure_11_5

theorem p230_l02_counterexample :
    (1,1) ∈ Level altitude 0 ∧ (1:ℝ) ≠ 0/(1-1^2) := by
  norm_num [Level,p229_l09,altitude]
abbrev OmittedVerticalLevel := p230_l02_counterexample

theorem p230_l04 {F : XY → ℝ} {v : XY → XY} (hv : ContDiff ℝ 1 v)
    (h : Induces F v) : ContDiff ℝ 2 F := by
  obtain ⟨hF,rfl⟩ := h
  change ContDiff ℝ (1+1) F
  refine contDiff_succ_iff_fderiv_apply.mpr ⟨hF,by simp,fun w => ?_⟩
  have he : (fun p => fderiv ℝ F p w) =
      (fun p => w.1 * (-(LevelField F p).2) + w.2 * (LevelField F p).1) := by
    funext p; rw [split_form]; simp [LevelField,p229_l17]
  rw [he]
  exact (contDiff_const.mul hv.snd.neg).add (contDiff_const.mul hv.fst)
abbrev TwiceSmoothPotential := @p230_l04

theorem p230_l08 {F : XY → ℝ} (hf : ContDiff ℝ 2 F) (p a b : XY) :
    fderiv ℝ (fun q => fderiv ℝ F q b) p a = fderiv ℝ (fun q => fderiv ℝ F q a) p b := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiable_one p
  rw [fderiv_clm_apply hd (differentiableAt_const b),
      fderiv_clm_apply hd (differentiableAt_const a)]
  simpa using (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) a b
abbrev InterchangeSecondPartials := @p230_l08

theorem p230_l09 {F : XY → ℝ} {v : XY → XY} (hv : ContDiff ℝ 1 v)
    (h : Induces F v) (p : XY) :
    fderiv ℝ (fun q => (v q).1) p (1,0) = -fderiv ℝ (fun q => (v q).2) p (0,1) := by
  have he := p230_l08 (p230_l04 hv h) p (1,0) (0,1)
  rw [← h.2]
  change _ = -fderiv ℝ (-(fun q => fderiv ℝ F q (1,0))) p (0,1)
  simpa [fderiv_neg,LevelField,p229_l17] using he
abbrev NecessaryDivergenceTest := @p230_l09

lemma impossible {v : XY → XY} (hv : ContDiff ℝ 1 v) {a b x y : ℝ}
    (hx : HasDerivAt (fun r => (v (r,y)).1) a x)
    (hy : HasDerivAt (fun r => (v (x,r)).2) b y)
    (hne : a ≠ -b) : ¬ ∃ F, Induces F v := by
  rintro ⟨F,hF⟩
  exact hne ((hx.unique (dx hv.fst.differentiable_one x y)).trans
    ((p230_l09 hv hF (x,y)).trans (congrArg Neg.neg ((dy hv.snd.differentiable_one x y).unique hy))))

theorem p230_l11 : ¬ ∃ F, Induces F radial :=
  impossible (v := radial) (by unfold radial; fun_prop)
    (hasDerivAt_id' 0) (hasDerivAt_id' 0) (by norm_num)
abbrev RadialFieldHasNoPotential := p230_l11

theorem exercise_11_3_1 : ¬ ∃ F, Induces F v1 :=
  impossible (v := v1) (by unfold v1; fun_prop)
    (hasDerivAt_const 0 (1:ℝ)) (hasDerivAt_id' 0) (by norm_num)
abbrev FanHasNoPotential := exercise_11_3_1

theorem exercise_11_3_2 : Induces (fun p => p.1*p.2) v2 := by
  apply build (by fun_prop)
  · intro x y; simpa [v2] using (hasDerivAt_id' x).mul_const y
  · intro x y; simpa [v2] using (hasDerivAt_id' y).const_mul x
abbrev ProductPotential := exercise_11_3_2

theorem p229_l17_converse_counterexample :
    ¬ IsPreconnected (Level (fun p => p.1*p.2) 1) := by
  intro hc
  have ha : ((-1,-1) : XY) ∈ Level (fun p => p.1*p.2) 1 := by norm_num [Level,p229_l09]
  have hb : ((1,1) : XY) ∈ Level (fun p => p.1*p.2) 1 := by norm_num [Level,p229_l09]
  obtain ⟨p,hp,h⟩ := hc.intermediate_value ha hb continuous_fst.continuousOn
    (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)
  change p.1 * p.2 = 1 at hp
  simp [h] at hp
abbrev DisconnectedRegularContour := p229_l17_converse_counterexample

theorem p237_l24_counterexample :
    ∃ F : XY → ℝ, Continuous F ∧ ¬ DifferentiableAt ℝ F 0 := by
  refine ⟨fun p => |p.1|, continuous_fst.abs,fun hf => not_differentiableAt_abs_zero ?_⟩
  let l (t : ℝ) : XY := (t,0)
  have h : DifferentiableAt ℝ (fun p : XY => |p.1|) (l 0) := hf
  exact h.comp 0 (show DifferentiableAt ℝ l 0 by unfold l; fun_prop)
abbrev ContinuousHeightWithCrease := p237_l24_counterexample

theorem exercise_11_3_3 : Induces (fun p => (p.2^2-p.1^2)/2) v3 := by
  apply build (by fun_prop)
  · intro x y
    exact ((((hasDerivAt_id' x).pow 2).const_sub (y^2)).div_const 2).congr_deriv
      (by simp only [v3]; ring)
  · intro x y
    exact ((((hasDerivAt_id' y).pow 2).sub_const (x^2)).div_const 2).congr_deriv
      (by simp only [v3]; ring)
abbrev DifferenceOfSquaresPotential := exercise_11_3_3

theorem exercise_11_3_4 : Induces (fun p => (p.1^2+p.2^2)/2) v4 := by
  apply build (by fun_prop)
  · intro x y
    exact ((((hasDerivAt_id' x).pow 2).add_const (y^2)).div_const 2).congr_deriv
      (by simp only [v4]; ring)
  · intro x y
    exact ((((hasDerivAt_id' y).pow 2).const_add (x^2)).div_const 2).congr_deriv
      (by simp only [v4]; ring)
abbrev CircularPotential := exercise_11_3_4

theorem exercise_11_3_5 : ¬ ∃ F, Induces F v5 :=
  impossible (v := v5) (by unfold v5; fun_prop)
    ((hasDerivAt_id' 0).const_mul 4) (hasDerivAt_id' 0) (by norm_num)
abbrev StretchHasNoPotential := exercise_11_3_5

theorem exercise_11_3_6 : ¬ ∃ F, Induces F v6 :=
  impossible (v := v6) (by unfold v6; fun_prop)
    (((hasDerivAt_id' 0).pow 2).sub_const 1) (hasDerivAt_id' 0) (by norm_num)
abbrev RiccatiFieldHasNoPotential := exercise_11_3_6

theorem exercise_11_3_7 : Induces (fun p => p.2^3/3 - p.1^2*p.2) v7 := by
  apply build (by fun_prop)
  · intro x y
    exact ((((hasDerivAt_id' x).pow 2).mul_const y).const_sub (y^3/3)).congr_deriv
      (by simp only [v7]; ring)
  · intro x y
    exact ((((hasDerivAt_id' y).pow 3).div_const 3).sub
      ((hasDerivAt_id' y).const_mul (x^2))).congr_deriv (by simp only [v7]; ring)
abbrev CubicPotential := exercise_11_3_7

theorem exercise_11_3_8 : ¬ ∃ F, Induces F v8 :=
  impossible (v := v8) (x := 0) (y := 0) (by unfold v8; fun_prop)
    (hasDerivAt_id' 0) (((hasDerivAt_id' 0).pow 2).const_sub (0^2)) (by norm_num)
abbrev VerticalQuadraticHasNoPotential := exercise_11_3_8

theorem p237_l26 (F : XY → ℝ) (p : XY) (_ : DifferentiableAt ℝ F p) :
    Critical (LevelField F) p ↔ fderiv ℝ F p = 0 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change fderiv ℝ F p (0,1) = 0 at h₁
    change -fderiv ℝ F p (1,0) = 0 at h₂
    refine ContinuousLinearMap.ext fun w => ?_
    rw [split_form]; simp [h₁,neg_eq_zero.mp h₂]
  · intro h; simp [Critical,definition_11_2,LevelField,p229_l17,h,Prod.ext_iff]
abbrev HorizontalTangentTest := p237_l26

end
end Kinsey.TopologyOfSurfaces.Chapter11
