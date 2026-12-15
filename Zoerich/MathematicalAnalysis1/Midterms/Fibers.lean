import Zoerich.MathematicalAnalysis1.Midterms.MeanVelocity
import Zoerich.MathematicalAnalysis1.Chapter08.Graph
import Zoerich.MathematicalAnalysis1.Chapter08.ImplicitProblems

namespace Zoerich.MathematicalAnalysis1.Midterms
noncomputable section
open Set Filter Topology Metric Chapter07 Chapter08

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

-- 570:22-22 On an open convex domain each line section is an interval; choose either coordinate direction.
theorem midterm_4_3_b {U : Set E} (o : IsOpen U) (c : Convex ℝ U)
    (x e : E) (f : E → ℝ)
    (d : ∀ t : ℝ, x+t • e ∈ U → HasDerivAt (fun s : ℝ => f (x+s • e)) 0 t)
    {r s : ℝ} (a : x+r • e ∈ U) (b : x+s • e ∈ U) : f (x+r • e) = f (x+s • e) := by
  have h : IsOpen {t : ℝ | x+t • e ∈ U} := o.preimage (by fun_prop : Continuous (fun t : ℝ => x+t • e))
  have k : Convex ℝ {t : ℝ | x+t • e ∈ U} := by
    intro u hu v hv α β p q w
    have t := c hu hv p q w
    change x+(α*u+β*v) • e ∈ U
    rw [show x+(α*u+β*v) • e = α • (x+u • e)+β • (x+v • e) by
      simp only [smul_add,smul_smul]; rw [add_add_add_comm,← add_smul,w,one_smul,add_smul]]
    exact t
  exact h.is_const_of_deriv_eq_zero k.isPreconnected
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) (fun t ht => (d t ht).deriv) a b
abbrev ConstantLineSections := @midterm_4_3_b

-- 570:18-21 A Euclidean disk has convex fibers.
theorem midterm_4_3_a (z x e : Point 2) (R : ℝ) (f : Point 2 → ℝ)
    (d : ∀ t : ℝ, x+t • e ∈ ball z R → HasDerivAt (fun s : ℝ => f (x+s • e)) 0 t)
    {r s : ℝ} (a : x+r • e ∈ ball z R) (b : x+s • e ∈ ball z R) :
    f (x+r • e) = f (x+s • e) :=
  midterm_4_3_b isOpen_ball (convex_ball z R) x e f d a b
abbrev ConstantDiskSections := @midterm_4_3_a

-- 570:23-23 A slit admits two different values on a disconnected vertical section.
abbrev midterm_4_3_c := @exercise_8_4_1_a
abbrev SlitRegionPartial := @midterm_4_3_c

-- 570:24-28 The chord velocity belongs to the convex hull itself, without taking its closure.
abbrev midterm_4_3_d := @midterm_2_13_b
abbrev MeanVelocityRevisited := @midterm_4_3_d

-- 570:29-33 On regular solved slices with all three denominators nonzero the product is −1.
abbrev midterm_4_4_a := @exercise_8_5_5_a
abbrev CyclicPartialRevisited := @midterm_4_4_a

-- 570:33-37 At xy/z=1 the solved charts are z=xy, y=z/x and x=z/y.
theorem midterm_4_4_a_gas {x y z : ℝ} (p : x ≠ 0) (q : y ≠ 0) (r : z ≠ 0)
    (h : x*y/z-1 = 0) :
    HasDerivAt (fun t => x*t) x y ∧ HasDerivAt (fun t => z/t) (-z/x^2) x ∧
    HasDerivAt (fun t => t/y) (1/y) z ∧ x*(-z/x^2)*(1/y) = -1 := by
  refine ⟨by simpa using (hasDerivAt_id' y).const_mul x,?_,
    (hasDerivAt_id' z).div_const y,?_⟩
  · convert (hasDerivAt_const x z).div (hasDerivAt_id' x) p using 1; ring
  have e := (div_eq_iff r).mp (sub_eq_zero.mp h)
  field_simp; nlinarith
abbrev IdealGasCyclicCharts := @midterm_4_4_a_gas

-- 570:38-41 Both solved derivatives must exist as finite reciprocal ratios.
theorem midterm_4_4_b (A B : ℝ) (p : A ≠ 0) (q : B ≠ 0) : (-A/B)*(-B/A) = 1 := by
  field_simp
abbrev ReciprocalSliceDerivatives := @midterm_4_4_b

-- 570:42-42 Product around any regular cycle of n coordinates.
abbrev midterm_4_4_c := @exercise_8_5_5_c
abbrev GeneralImplicitCycle := @midterm_4_4_c

-- 570:43-47 The implicit theorem supplies the local branch and first jet −Fᵧ⁻¹Fₓ.
abbrev midterm_4_4_d_branch := @theorem_8_5_1
abbrev ImplicitFirstJet := @midterm_4_4_d_branch

-- 570:43-47 Along x₀+tu, solve for velocity and acceleration; the quadratic coefficient is half the latter.
theorem midterm_4_4_d (F : E × V → V) (x u : E) (y v : ℝ → V) (a : V)
    (D : E × V →L[ℝ] V) (H : E × V →L[ℝ] E × V →L[ℝ] V) (B : V ≃L[ℝ] V)
    (b : ∀ w, D (0,w) = B w)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), F (x+t • u,y t) = 0)
    (d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt y (v t) t)
    (d₂ : HasDerivAt v a 0)
    (k : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ F (x+t • u,y t))
    (j : HasFDerivAt F D (x,y 0)) (j₂ : HasFDerivAt (fderiv ℝ F) H (x,y 0)) :
    v 0 = -B.symm (D (u,0)) ∧ (2:ℝ)⁻¹ • a = (-(2:ℝ)⁻¹) • B.symm (H (u,v 0) (u,v 0)) := by
  let c := fun t : ℝ => (x+t • u,y t)
  have c₀ : c 0 = (x,y 0) := by simp [c]
  have s : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt c (u,v t) t := by
    filter_upwards [d] with t ht
    exact (by simpa using ((hasDerivAt_id' t).smul_const u).const_add x :
      HasDerivAt (fun t : ℝ => x+t • u) u t).prodMk ht
  have z : ∀ᶠ t in 𝓝 (0:ℝ), fderiv ℝ F (c t) (u,v t) = 0 := by
    filter_upwards [s,k,eventually_eventually_nhds.mpr h] with t dt kt ht
    exact (kt.hasFDerivAt.comp_hasDerivAt t dt).unique
      ((hasDerivAt_const t (0:V)).congr_of_eventuallyEq ht)
  have j₀ : fderiv ℝ F (c 0) = D := by rw [c₀,j.fderiv]
  have l := z.self_of_nhds
  rw [j₀,show (u,v 0) = (u,(0:V))+(0,v 0) by simp,map_add,b] at l
  rw [← c₀] at j₂
  have m := ((j₂.comp_hasDerivAt 0 s.self_of_nhds).clm_apply
    ((hasDerivAt_const (0:ℝ) u).prodMk d₂)).unique
    ((hasDerivAt_const (0:ℝ) (0:V)).congr_of_eventuallyEq z)
  simp only [Function.comp_apply,j₀,b] at m
  have w : a = -B.symm (H (u,v 0) (u,v 0)) := by
    apply B.injective; rw [map_neg,B.apply_symm_apply]; exact eq_neg_of_add_eq_zero_right m
  refine ⟨B.injective (by rw [map_neg,B.apply_symm_apply]; exact eq_neg_of_add_eq_zero_right l),?_⟩
  rw [w,neg_smul,smul_neg]
abbrev ImplicitQuadraticJet := @midterm_4_4_d

end
end Zoerich.MathematicalAnalysis1.Midterms
