import Trench.IntroductionToRealAnalysis.Chapter06.Estimates
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Function Matrix
open scoped Topology ContDiff
open Chapter05 (E)
variable {n m : ℕ}

theorem actDet (A : Mat n n) : (act A).det = A.det := by
  change LinearMap.det A.toEuclideanLin = _
  rw [show A.toEuclideanLin = toLin (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin n)) A from rfl,
    LinearMap.det_toLin]

theorem invertibleIff (L : E n →L[ℝ] E n) : L.IsInvertible ↔ L.det ≠ 0 := by
  constructor
  · rintro ⟨A,rfl⟩
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  · exact fun h => ⟨L.toContinuousLinearEquivOfDetNeZero h,
      L.coe_toContinuousLinearEquivOfDetNeZero h⟩

theorem actInvertible {A : Mat n n} (h : A.det ≠ 0) : (act A).IsInvertible :=
  (invertibleIff _).mpr (by rwa [actDet])

-- The derivative in the last block of variables, as a matrix.
theorem lastBlock {F : E n × E m → E m} {z : E n × E m} (d : DifferentiableAt ℝ F z) :
    fderiv ℝ F z ∘L .inr ℝ (E n) (E m) = act (D (fun v => F (z.1,v)) z.2) := by
  have r := d.hasFDerivAt.comp (f := fun y => (z.1,y)) z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  exact ((p392_l03 r.differentiableAt).trans r.fderiv).symm

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem openImage {U : Set X} (o : IsOpen U) {f : X → Y} (c : ContDiffOn ℝ 1 f U)
    (d : ∀ x ∈ U, ∃ A : X ≃L[ℝ] Y, HasFDerivAt f A.toContinuousLinearMap x) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨A,a⟩ := d x hx
  have s := (c.contDiffAt (o.mem_nhds hx)).hasStrictFDerivAt' a one_ne_zero
  rw [← s.map_nhds_eq_of_equiv]
  exact image_mem_map (o.mem_nhds hx)

omit [CompleteSpace Y] in
-- Shrink the neighborhood to where the local inverse is continuously differentiable.
theorem localInverse {U : Set X} (o : IsOpen U) {p : X} (hp : p ∈ U) {f : X → Y}
    (c : ContDiffOn ℝ 1 f U) (A : X ≃L[ℝ] Y) (d : HasFDerivAt f A.toContinuousLinearMap p) :
    ∃ (V : Set X) (g : Y → X), IsOpen V ∧ IsOpen (f '' V) ∧ p ∈ V ∧ V ⊆ U ∧
      LeftInvOn g f V ∧ ContDiffOn ℝ 1 g (f '' V) := by
  have a := c.contDiffAt (o.mem_nhds hp)
  let H := a.toOpenPartialHomeomorph f d one_ne_zero
  have hs : p ∈ H.source := a.mem_toOpenPartialHomeomorph_source d one_ne_zero
  have t : ContDiffAt ℝ 1 H.symm (f p) := a.to_localInverse d one_ne_zero
  obtain ⟨W,w,ow,pw⟩ := mem_nhds_iff.mp
    ((t.eventually (by simp)).and (H.open_target.mem_nhds (H.map_source hs)))
  let V := U ∩ (H.source ∩ H ⁻¹' W)
  have v : IsOpen V := o.inter (H.isOpen_inter_preimage ow)
  have b : V ⊆ H.source := fun _ h => h.2.1
  refine ⟨V,H.symm,v,H.isOpen_image_of_subset_source v b,⟨hp,hs,pw⟩,fun _ h => h.1,
    fun x h => H.left_inv (b h),?_⟩
  rintro _ ⟨x,h,rfl⟩
  exact (w h.2.2).1.contDiffWithinAt

theorem implicitNear {U : Set (X × Y)} (o : IsOpen U) {p : X} {q : Y} (hp : (p,q) ∈ U)
    {f : X × Y → Y} (c : ContDiffOn ℝ 1 f U) (z : f (p,q) = 0)
    (d : (fderiv ℝ f (p,q) ∘L .inr ℝ X Y).IsInvertible) :
    ∃ (N : Set X) (T : Set Y) (g : X → Y), IsOpen N ∧ IsOpen T ∧ p ∈ N ∧ q ∈ T ∧
      N ×ˢ T ⊆ U ∧ MapsTo g N T ∧ g p = q ∧ ContDiffOn ℝ 1 g N ∧
      ∀ x ∈ N, ∀ y ∈ T, f (x,y) = 0 ↔ g x = y := by
  have a := c.contDiffAt (o.mem_nhds hp)
  let g := a.implicitFunction one_ne_zero d
  have e : g p = q := a.implicitFunction_apply_self one_ne_zero d
  have s : ContDiffAt ℝ 1 g p := a.contDiffAt_implicitFunction one_ne_zero d
  obtain ⟨N,T,oN,pn,ot,qt,b⟩ := mem_nhds_prod_iff'.mp
    (inter_mem (o.mem_nhds hp) (a.eventually_apply_eq_iff_implicitFunction one_ne_zero d))
  obtain ⟨M,w,om,pm⟩ := mem_nhds_iff.mp ((s.eventually (by simp)).and
    (s.continuousAt.eventually (ot.mem_nhds (by rwa [e]))))
  refine ⟨N ∩ M,T,g,oN.inter om,ot,⟨pn,pm⟩,qt,fun x h => (b ⟨h.1.1,h.2⟩).1,
    fun x h => (w h.2).2,e,fun x h => (w h.2).1.contDiffWithinAt,fun x hx y hy => ?_⟩
  have r := (b (show (x,y) ∈ N ×ˢ T from ⟨hx.1,hy⟩)).2
  simpa only [mem_setOf_eq,z] using r
end

def cubes (x : E n) : E n := WithLp.toLp 2 fun i => (x i)^3

theorem cubesFacts (n : ℕ) : Bijective (cubes (n := n)) ∧
    HasFDerivAt (cubes (n := n)) (0 : E n →L[ℝ] E n) 0 := by
  have k : Odd 3 := by decide
  refine ⟨⟨fun x y h => ?_,fun y => ?_⟩,?_⟩
  · ext i; exact k.strictMono_pow.injective (congrArg (fun z : E n => z i) h)
  · have b : Tendsto (fun r : ℝ => r^3) atBot atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop three_ne_zero).comp
        tendsto_neg_atBot_atTop)).congr fun r => by simp only [Function.comp_apply]; ring
    have s : Surjective fun r : ℝ => r^3 :=
      (continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero) b
    choose r hr using s
    exact ⟨WithLp.toLp 2 fun i => r (y i),by ext i; exact hr (y i)⟩
  · rw [← hasFDerivWithinAt_univ,hasFDerivWithinAt_piLp 2]
    intro i
    have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : E n) i).pow 3).hasFDerivWithinAt (s := univ)
    convert! h using 1
    ext v; simp

end Trench.IntroductionToRealAnalysis.Chapter06
