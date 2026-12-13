import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.SmoothPartials
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Instances.Matrix

/-! §12.6.3. Split the coordinates into two Euclidean blocks, the free
variables first. Directions `(Axis i, 0)` and `(0, Axis j)` mean exactly
increments of the book's `xᵢ` and `uⱼ`, respectively. The norm on the product
induces the product topology. The two neighborhoods below are independent:
uniqueness is among *all* points of the second neighborhood. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology Matrix

section Rectangle

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : E × V → V} {a : E} {b : V}

theorem sysRectangle [CompleteSpace E] [CompleteSpace V]
    (hF : ContDiffAt ℝ 1 F (a, b)) (h₀ : F (a, b) = 0)
    (hJ : (fderiv ℝ F (a, b) ∘L .inr ℝ E V).IsInvertible)
    {W : Set (E × V)} (hW : W ∈ 𝓝 (a, b)) :
    ∃ (I : Set E) (J : Set V) (g : E → V),
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧ I ×ˢ J ⊆ W ∧
      g a = b ∧ MapsTo g I J ∧ ContDiffOn ℝ 1 g I ∧
      ∀ x ∈ I, ∀ y ∈ J, F (x, y) = 0 ↔ g x = y := by
  let g := hF.implicitFunction one_ne_zero hJ
  have ha : g a = b := hF.implicitFunction_apply_self one_ne_zero hJ
  have hg : ContDiffAt ℝ 1 g a := hF.contDiffAt_implicitFunction one_ne_zero hJ
  have he : {p : E × V | F p = 0 ↔ g p.1 = p.2} ∈ 𝓝 (a, b) := by
    filter_upwards [hF.eventually_apply_eq_iff_implicitFunction one_ne_zero hJ] with p hp
    exact (show F p = 0 ↔ g p.1 = p.2 from by rw [← h₀]; exact hp)
  obtain ⟨U, J, hU, haU, hJ', hbJ, hrect⟩ :=
    mem_nhds_prod_iff'.mp (inter_mem hW he)
  have hgj : g ⁻¹' J ∈ 𝓝 a := hg.continuousAt.preimage_mem_nhds
    (hJ'.mem_nhds (by rwa [ha]))
  have hgi : {x | ContDiffAt ℝ 1 g x} ∈ 𝓝 a := hg.eventually (by simp)
  obtain ⟨I, hi, hI, haI⟩ :=
    mem_nhds_iff.mp (inter_mem (hU.mem_nhds haU) (inter_mem hgj hgi))
  refine ⟨I, J, g, hI, haI, hJ', hbJ, ?_, ha, ?_, ?_, ?_⟩
  · exact fun p hp => (hrect (show p ∈ U ×ˢ J from ⟨(hi hp.1).1, hp.2⟩)).1
  · exact fun _ hx => (hi hx).2.1
  · exact fun x hx => (show ContDiffAt ℝ 1 g x from (hi hx).2.2).contDiffWithinAt
  · exact fun x hx y hy => (hrect (show (x, y) ∈ U ×ˢ J from ⟨(hi hx).1, hy⟩)).2

abbrev OpenRectangleForAnImplicitGraph := @sysRectangle

theorem sysChain {g : E → V} (hF : DifferentiableAt ℝ F (a, g a))
    (hg : DifferentiableAt ℝ g a) (h : ∀ᶠ x in 𝓝 a, F (x, g x) = 0) (v : E) :
    fderiv ℝ F (a, g a) (v, fderiv ℝ g a v) = 0 := by
  have hgraph := (hasFDerivAt_id (𝕜 := ℝ) a).prodMk hg.hasFDerivAt
  have hz : HasFDerivAt (fun x => F (x, g x)) (0 : E →L[ℝ] V) a :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : V) a).congr_of_eventuallyEq h
  have he := (hF.hasFDerivAt.comp a hgraph).unique hz
  exact DFunLike.congr_fun he v

abbrev DifferentiateTheZeroIdentityAlongAGraph := @sysChain

end Rectangle

variable {n m : ℕ}

abbrev sysMatrix (F : Rn n × Rn m → Rn m) (p : Rn n × Rn m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => fderiv ℝ F p (0, Axis j) i

abbrev sysColumn (F : Rn n × Rn m → Rn m) (p : Rn n × Rn m) (i : Fin n) :
    Fin m → ℝ := fun k => fderiv ℝ F p (Axis i, 0) k

abbrev DependentBlockJacobian := @sysMatrix
abbrev IndependentDerivativeColumn := @sysColumn

variable {F : Rn n × Rn m → Rn m} {p : Rn n × Rn m}

theorem p786_l30 (h : DifferentiableAt ℝ F p) (k : Fin m) (v : Rn n × Rn m) :
    HasLineDerivAt ℝ (fun q => F q k) (fderiv ℝ F p v k) p v :=
  (((EuclideanSpace.proj k : Rn m →L[ℝ] ℝ).hasFDerivAt).comp p
    h.hasFDerivAt).hasLineDerivAt v

abbrev SystemColumnsAreScalarCoordinateDerivatives := @p786_l30

private theorem sysInvertible (h : (sysMatrix F p).det ≠ 0) :
    (fderiv ℝ F p ∘L .inr ℝ (Rn n) (Rn m)).IsInvertible := by
  let L := fderiv ℝ F p ∘L .inr ℝ (Rn n) (Rn m)
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hm : sysMatrix F p = LinearMap.toMatrix e e L.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] <;> rfl
  rw [hm, LinearMap.det_toMatrix] at h
  exact ⟨L.toContinuousLinearEquivOfDetNeZero h, L.coe_toContinuousLinearEquivOfDetNeZero h⟩

private theorem sysDetContinuous (h : ContDiffAt ℝ 1 F p) :
    ContinuousAt (fun q => (sysMatrix F q).det) p := by
  let A (L : Rn n × Rn m →L[ℝ] Rn m) : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => L (0, Axis j) i
  have hc : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (EuclideanSpace.proj i : Rn m →L[ℝ] ℝ).continuous.comp
      (continuous_id.clm_apply (continuous_const (y := ((0 : Rn n), Axis j))))
  exact hc.matrix_det.continuousAt.comp (h.continuousAt_fderiv one_ne_zero)

private theorem sysMul (F : Rn n × Rn m → Rn m) (p : Rn n × Rn m) (v : Rn m) :
    sysMatrix F p *ᵥ (fun k => v k) = fun k => fderiv ℝ F p (0, v) k := by
  let L := fderiv ℝ F p ∘L .inr ℝ (Rn n) (Rn m)
  funext k
  let l := (EuclideanSpace.proj k : Rn m →L[ℝ] ℝ) ∘L L
  change (∑ j, l (Axis j) * v j) = l v
  calc
    _ = l (∑ j, v j • Axis j) := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [expandAxes]

private theorem sysCramer {A : Matrix (Fin m) (Fin m) ℝ} {v c : Fin m → ℝ}
    (h : A *ᵥ v = -c) (hA : A.det ≠ 0) (j : Fin m) :
    v j = -(A.updateCol j c).det / A.det := by
  have he : A.det • v = -A.cramer c := by
    calc
      _ = A.cramer (A *ᵥ v) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = _ := by rw [h, map_neg]
  rw [eq_div_iff hA, mul_comm]
  exact congrFun he j

theorem p786_l27 {D : Set (Rn n × Rn m)} {a : Rn n} {b : Rn m}
    (hD : IsOpen D) (hp : (a, b) ∈ D) (hF : ContDiffOn ℝ 1 F D)
    (h₀ : F (a, b) = 0) (hJ : (sysMatrix F (a, b)).det ≠ 0) :
    ∃ (I : Set (Rn n)) (J : Set (Rn m)) (g : Rn n → Rn m),
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧ I ×ˢ J ⊆ D ∧
      g a = b ∧ MapsTo g I J ∧ ContDiffOn ℝ 1 g I ∧
      (∀ x ∈ I, ∀ y ∈ J, F (x, y) = 0 ↔ g x = y) ∧
      (∀ i j, ContinuousOn (Partial (fun x => g x j) i) I) ∧
      ∀ x ∈ I, (sysMatrix F (x, g x)).det ≠ 0 ∧ ∀ i j,
        HasPartialAt (fun t => g t j) i x
          (-((sysMatrix F (x, g x)).updateCol j (sysColumn F (x, g x) i)).det /
            (sysMatrix F (x, g x)).det) := by
  have hc := hF.contDiffAt (hD.mem_nhds hp)
  have hw : D ∩ {q | (sysMatrix F q).det ≠ 0} ∈ 𝓝 (a, b) :=
    inter_mem (hD.mem_nhds hp) ((sysDetContinuous hc).eventually_ne hJ)
  obtain ⟨I, J, g, hI, ha, hJ', hb, hsub, hga, hgJ, hg, he⟩ :=
    sysRectangle hc h₀ (sysInvertible hJ) hw
  refine ⟨I, J, g, hI, ha, hJ', hb, hsub.trans inter_subset_left, hga, hgJ, hg, he, ?_, ?_⟩
  · intro i j
    exact ((continuousPartials_iff hI).mpr ((contDiffOn_piLp 2).mp hg j)).2 i
  intro x hx
  have hp' := hsub (show (x, g x) ∈ I ×ˢ J from ⟨hx, hgJ hx⟩)
  have df := (hF.contDiffAt (hD.mem_nhds hp'.1)).differentiableAt_one
  have dg := (hg.contDiffAt (hI.mem_nhds hx)).differentiableAt_one
  have hz : ∀ᶠ t in 𝓝 x, F (t, g t) = 0 := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact (he t ht (g t) (hgJ ht)).mpr rfl
  refine ⟨hp'.2, ?_⟩
  intro i j
  let v := fderiv ℝ g x (Axis i)
  have heq : sysMatrix F (x, g x) *ᵥ (fun k => v k) = -sysColumn F (x, g x) i := by
    rw [sysMul]
    have hs : fderiv ℝ F (x, g x) (0, v) = -fderiv ℝ F (x, g x) (Axis i, 0) := by
      rw [eq_neg_iff_add_eq_zero, ← map_add,
        show ((0 : Rn n), v) + (Axis i, 0) = (Axis i, v) by ext <;> simp]
      exact sysChain df dg hz (Axis i)
    rw [hs] <;> rfl
  rw [← sysCramer heq hp'.2 j]
  exact (((EuclideanSpace.proj j : Rn m →L[ℝ] ℝ).hasFDerivAt).comp x
    dg.hasFDerivAt).hasLineDerivAt (Axis i)

abbrev ImplicitSystemWithCramerPartials := @p786_l27

end Bruckner.ElementaryRealAnalysis.Chapter12
