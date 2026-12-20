import Lebl.BasicAnalysis2.Chapter08.Increments
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Metric Asymptotics
open scoped Topology Matrix RealInnerProductSpace
variable {n : ℕ}

theorem exercise_8_3_7_a (f : E n ≃ E n) (h : Differentiable ℝ f)
    (k : Differentiable ℝ f.symm) (p : E n) :
    (fderiv ℝ f.symm (f p)).comp (fderiv ℝ f p) = ContinuousLinearMap.id ℝ _ ∧
    (fderiv ℝ f p).comp (fderiv ℝ f.symm (f p)) = ContinuousLinearMap.id ℝ _ := by
  have aux (g : E n ≃ E n) (d : Differentiable ℝ g) (e : Differentiable ℝ g.symm) (x : E n) :
      (fderiv ℝ g.symm (g x)).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x (e _) (d _),show g.symm ∘ g = id by ext; simp]
    exact (hasFDerivAt_id _).fderiv
  exact ⟨aux f h k p,by simpa using aux f.symm k h (f p)⟩
abbrev DifferentialInverse := @exercise_8_3_7_a -- 45:3-8 Differentiating the two inverse identities gives an explicit two-sided inverse.

theorem exercise_8_3_7_b (f : E n ≃ E n) (h : Differentiable ℝ f)
    (k : Differentiable ℝ f.symm) (p : E n) (g : E n → E n)
    (d : DifferentiableAt ℝ g (f p)) (e : g (f p) = f p) :
    Jacobian g (f p) = Jacobian (f.symm ∘ g ∘ f) p := by
  have a := p042_l62 (h p) (k (f p))
  rw [show f.symm ∘ f = id by ext; simp] at a
  have b : Jacobian (id : E n → E n) p = 1 := by
    simp [Jacobian,definition_8_3_10]
    exact LinearMap.det_id
  rw [b] at a
  rw [p042_l62 (d.comp p (h p)) (k _),p042_l62 (h p) d,Function.comp_apply,e]
  linear_combination (Jacobian g (f p)) * a
abbrev FixedPointJacobian := @exercise_8_3_7_b -- 45:9-10 The Jacobian of a conjugate at the corresponding fixed point is unchanged.

theorem exercise_8_3_8 (f : E 2 → ℝ) (df : Differentiable ℝ f)
    (hz : ∀ z, f z = 0 ↔ z 1 = 0) (hg : Gradient f 0 = plane 0 1) (z : E 2) :
    (0 < z 1 → 0 < f z) ∧ (z 1 < 0 → f z < 0) := by
  have near := ((p042_l03 (df 0) z).tendsto_slope_zero_right)
  have h0 := (hz 0).mpr rfl
  simp [hg,p020_l18,Fin.sum_univ_two,plane,h0] at near
  have c : Continuous (fun r : ℝ => f (r • z)) := df.continuous.comp (continuous_id.smul continuous_const)
  have aux (a : ℝ) (ha : 0 < a) (hn : z 1 ≠ 0) :
      ¬ (f (a • z) ≤ 0 ∧ 0 ≤ f z) ∧ ¬ (f z ≤ 0 ∧ 0 ≤ f (a • z)) := by
    have no : (0 : ℝ) ∉ (fun r : ℝ => f (r • z)) '' Ioi (0:ℝ) := by
      rintro ⟨r,hr,he⟩
      exact mul_ne_zero (ne_of_gt hr) hn ((hz _).mp he)
    constructor
    · intro he
      apply no
      exact isPreconnected_Ioi.intermediate_value ha (show (1:ℝ) ∈ Ioi 0 by simp)
        c.continuousOn (by simpa using he)
    · intro he
      apply no
      exact isPreconnected_Ioi.intermediate_value (show (1:ℝ) ∈ Ioi 0 by simp) ha
        c.continuousOn (by simpa using he)
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (near.eventually (lt_mem_nhds h))).exists
    exact lt_of_not_ge fun k => (aux a ha h.ne').2 ⟨k,
      le_of_not_gt fun e => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ha)) e.le)) he⟩
  · intro h
    obtain ⟨a,ha,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (near.eventually (gt_mem_nhds h))).exists
    exact lt_of_not_ge fun k => (aux a ha h.ne).1 ⟨le_of_not_gt fun e =>
      (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt ha)) e.le)) he,k⟩
abbrev VerticalSign := exercise_8_3_8 -- 45:11-12 Propagate the sign of the initial ray slope by the intermediate value property.

abbrev p045_l13 := @IsLocalMaxOn
abbrev RelativeMaximum := @p045_l13 -- 45:13-14 Compare with nearby points of the domain only.
abbrev p045_l14 := @IsLocalMinOn
abbrev RelativeMinimum := @p045_l14 -- 45:13-14 Reverse the neighborhood comparison for a minimum.

theorem exercise_8_3_9 {U : Set (E n)} (hu : IsOpen U) {p : E n} (hp : p ∈ U)
    {f : E n → ℝ} (d : DifferentiableAt ℝ f p) (h : IsLocalMaxOn f U p) :
    HasFDerivAt f (0 : E n →L[ℝ] ℝ) p := (h.isLocalMax (hu.mem_nhds hp)).fderiv_eq_zero ▸ d.hasFDerivAt
abbrev CriticalAtMaximum := @exercise_8_3_9 -- 45:15-16 At a differentiable interior maximum the entire linear map vanishes.

theorem exercise_8_3_10 (f : E 2 → ℝ) (df : Differentiable ℝ f)
    (h : ∀ x : E 2, x 0^2+x 1^2 = 1 → f x = 0) :
    ∃ p, ∀ j, HasPartial f 0 p j := by
  have claim : ∃ p, IsLocalExtr f p := by
    let K := closedBall (0:E 2) 1
    have ne : K.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
    have hc : IsCompact K := isCompact_closedBall _ _
    obtain ⟨a,ha,ma⟩ := hc.exists_isMaxOn ne df.continuous.continuousOn
    obtain ⟨b,hb,mb⟩ := hc.exists_isMinOn ne df.continuous.continuousOn
    have bd (x : E 2) (hx : x ∈ K) (h' : ¬ dist x 0 < 1) : f x = 0 := by
      have e := le_antisymm (mem_closedBall.mp hx) (le_of_not_gt h')
      rw [dist_zero_right] at e
      apply h
      have E := EuclideanSpace.real_norm_sq_eq x
      rw [e,one_pow,Fin.sum_univ_two] at E
      exact E.symm
    by_cases h₁ : dist a 0 < 1
    · exact ⟨a,Or.inr (ma.isLocalMax (closedBall_mem_nhds_of_mem h₁))⟩
    by_cases h₂ : dist b 0 < 1
    · exact ⟨b,Or.inl (mb.isLocalMin (closedBall_mem_nhds_of_mem h₂))⟩
    have localMax : IsMaxOn f K 0 := fun x hx =>
      (ma hx).trans ((show f a ≤ f b by rw [bd a ha h₁,bd b hb h₂]).trans (mb (mem_closedBall_self zero_le_one)))
    exact ⟨0,Or.inr (localMax.isLocalMax (closedBall_mem_nhds _ zero_lt_one))⟩
  obtain ⟨p,hp⟩ := claim
  exact ⟨p,fun j => by simpa [hp.fderiv_eq_zero] using (df p).hasFDerivAt.hasLineDerivAt (axis j)⟩
abbrev DiskExtremum := exercise_8_3_10 -- 45:17-20 An interior extremum exists unless the closed disk is already constant.

def peano (x : E 2) := (x 0-x 1^2)*(2*x 1^2-x 0)
theorem exercise_8_3_11_a : HasFDerivAt peano (0 : E 2 →L[ℝ] ℝ) 0 := by
  have a : DifferentiableAt ℝ (fun x : E 2 => x 0-x 1^2) 0 := by fun_prop
  have b : DifferentiableAt ℝ (fun x : E 2 => 2*x 1^2-x 0) 0 := by fun_prop
  simpa [peano] using! a.hasFDerivAt.mul b.hasFDerivAt
abbrev PeanoCritical := exercise_8_3_11_a -- 45:21-23 Both factors vanish so the product derivative is zero.
theorem exercise_8_3_11_b (v : E 2) : IsLocalMax (fun t : ℝ => peano (t • v)) 0 := by
  by_cases hv : v 0 = 0
  · exact Eventually.of_forall fun t => by simp [peano,hv]; nlinarith [sq_nonneg ((t*v 1)^2)]
  let a := fun t : ℝ => (v 0-t*v 1^2)*(2*t*v 1^2-v 0)
  have e : a 0 < 0 := by simp [a]; nlinarith [sq_pos_of_ne_zero hv]
  filter_upwards [((show Continuous a by unfold a; fun_prop).tendsto 0).eventually (gt_mem_nhds e)] with t ht
  have k := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (le_of_lt ht)
  simp [peano,a] at k ⊢; linarith
abbrev PeanoRayMaxima := exercise_8_3_11_b -- 45:24-27 Factor out a square and use the sign of the residual near zero; handle vertical lines separately.
theorem exercise_8_3_11_c : ¬ IsLocalMax peano 0 := by
  intro h
  let p := fun t : ℝ => plane (3*t^2/2) t
  have t : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous p := continuousPlane (by fun_prop) continuous_id
    have e : p 0 = 0 := by ext i; fin_cases i <;> simp [p,plane]
    simpa [e] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r,hr,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (t.eventually h)).exists
  change peano (p r) ≤ peano 0 at he
  simp [peano,p,plane] at he
  nlinarith [pow_pos (show 0 < r from hr) 4]
abbrev PeanoRidge := exercise_8_3_11_c -- 45:28-28 Approaching on the intermediate parabola yields positive values.

theorem exercise_8_3_12 (f : ℝ → E n) (df : Differentiable ℝ f) (h : ∀ x, ‖f x‖ = 1)
    (t : ℝ) : ⟪deriv f t,f t⟫ = 0 := by
  have e := (df t).hasDerivAt.norm_sq
  simp only [h,one_pow] at e
  rw [real_inner_comm]
  linarith [e.unique (hasDerivAt_const t (1:ℝ))]
abbrev SphereVelocity := @exercise_8_3_12 -- 45:29-36 A unit-length position constraint makes velocity tangent to the sphere.

def shear (φ : ℝ → ℝ) (z : E 2) := plane (z 0) (z 1+φ (z 0))
theorem exercise_8_3_13 (φ : ℝ → ℝ) (d : Differentiable ℝ φ) (z : E 2) :
    HasFDerivAt (shear φ) (op !![1,0;deriv φ (z 0),1]) z := by
  apply vectorDerivative.mpr
  intro i
  fin_cases i
  · convert! (coord (n := 2) 0).hasFDerivAt (𝕜 := ℝ) (x := z) using 1
    ext v; change op _ v 0 = v 0; simp [p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
  · convert! ((coord (n := 2) 1).hasFDerivAt (x := z)).add
      ((d (z 0)).hasDerivAt.comp_hasFDerivAt z (coord 0).hasFDerivAt) using 1
    ext v
    change op _ v 1 = v 1 + deriv φ (z 0)*v 0
    simp [p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,add_comm]; ring
abbrev VerticalShearDerivative := exercise_8_3_13 -- 45:37-39 The variable vertical shear contributes one lower triangular coefficient.

theorem exercise_8_3_14 {f g h : E n → ℝ} {p : E n} {A : E n →L[ℝ] ℝ}
    (df : HasFDerivAt f A p) (dh : HasFDerivAt h A p) (ef : f p = g p) (eh : h p = g p)
    (b : ∀ᶠ x in 𝓝 p, f x ≤ g x ∧ g x ≤ h x) : HasFDerivAt g A p := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff] at df dh ⊢
  intro c hc
  filter_upwards [df hc,dh hc,b] with x hx hy hxy
  simp only [Real.norm_eq_abs,abs_le,ef,eh] at hx hy ⊢
  constructor <;> linarith [hxy.1,hxy.2]
abbrev SqueezedDerivative := @exercise_8_3_14 -- 45:40-44 A common linear approximation passes to any intervening germ with the same central value.

theorem exercise_8_3_15 (f : E n → ℝ) (p q : E n)
    (d : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ f x) :
    ∃ x ∈ segment ℝ p q, ⟪Gradient f x,q-p⟫ = f q-f p := by
  obtain ⟨x,hx,e⟩ := domain_mvt (f' := fderiv ℝ f)
    (fun x hx => (d x hx).hasFDerivAt.hasFDerivWithinAt) (convex_segment p q)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  exact ⟨x,hx,by rw [← p040_l103 (d x hx),e]⟩
abbrev ScalarSegmentMean := @exercise_8_3_15 -- 45:45-47 Only the contained segment is needed, including the coincident endpoint case.

end Lebl.BasicAnalysis2.Chapter08
