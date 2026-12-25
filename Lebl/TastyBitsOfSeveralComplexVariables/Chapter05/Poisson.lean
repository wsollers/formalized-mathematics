import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Hardy
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Martinelli
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Complex InnerProductSpace MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate ContDiff
variable {n : ℕ} {U : Set (Space n)} {σ : Measure (Surface U)}

private def quarterTurn (n : ℕ) : E n ≃ₗᵢ[ℝ] E n where
  toFun x := I • x
  invFun x := (-I) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  norm_map' _ := by simp [norm_smul]

-- Tracing the complex Hessian in a real orthonormal frame and in its
-- quarter turn gives the same trace with the opposite sign.
theorem p165_l36 {D : Set (E n)} {f : E n → ℂ} (o : IsOpen D)
    (h : DifferentiableOn ℂ f D) : HarmonicOnNhd f D := by
  intro x hx
  have c : ContDiffAt ℂ 2 f x := (analytic_euclid o h x hx).contDiffAt
  refine ⟨c.restrict_scalars ℝ,?_⟩
  filter_upwards [c.restrictScalars_iteratedFDeriv_eventuallyEq (𝕜 := ℝ)] with y hy
  let v := stdOrthonormalBasis ℝ (E n)
  have neg (a : E n) : iteratedFDeriv ℝ 2 f y ![quarterTurn n a,quarterTurn n a] =
      -(iteratedFDeriv ℝ 2 f y ![a,a]) := by
    rw [← hy]
    have t := (iteratedFDeriv ℂ 2 f y).map_smul_univ (fun _ => I) ![a,a]
    have e : (fun i : Fin 2 => I • ![a,a] i) = ![quarterTurn n a,quarterTurn n a] := by
      funext i; fin_cases i <;> rfl
    simpa only [e,Fin.prod_univ_two,I_mul_I,neg_one_smul,Function.comp_apply,
      ContinuousMultilinearMap.coe_restrictScalars] using t
  have t := congrFun ((laplacian_eq_iteratedFDeriv_orthonormalBasis f v).symm.trans
    (laplacian_eq_iteratedFDeriv_orthonormalBasis f (v.map (quarterTurn n)))) y
  simp only [OrthonormalBasis.map_apply,neg,Finset.sum_neg_distrib] at t
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v,Pi.zero_apply]
  linear_combination t / 2
abbrev HolomorphicIsHarmonic := @p165_l36

-- The two properties of the density used in §5.3. The proof of p165_l35
-- in Chapter05.Dirichlet constructs such a density for a bounded smooth
-- domain. Its test class includes every continuous harmonic trace.
def DirichletData (P : Space n → TraceL2 σ) : Prop :=
  ContinuousOn P U ∧ ∀ f : Space n → ℂ, ContinuousOn f (closure U) →
    HarmonicOnNhd (f ∘ (euclid n).symm) ((euclid n).symm ⁻¹' U) →
    ∀ z ∈ U, (∫ x, f x.val * conj (P z x) ∂σ) = f z

variable {P : Space n → TraceL2 σ}

theorem p165_l37 (o : IsOpen U) (p : DirichletData P)
    {f : Space n → ℂ} (h : f ∈ p165_l15 U) {F : H σ}
    (e : (fun x : Surface U => f x) =ᵐ[σ] F.val) {z} (hz : z ∈ U) :
    p165_l30 P F z = f z := by
  have d := p165_l36 (o.preimage (euclid n).symm.continuous)
    (h.1.comp (euclid n).symm.differentiable.differentiableOn (mapsTo_preimage _ _))
  refine (integral_congr_ae ?_).trans (p.2 f h.2 d z hz)
  filter_upwards [e] with x hx using congrArg (· * conj (P z x)) hx.symm
abbrev ReproduceHolomorphicTraces := @p165_l37

theorem p166_l13 (o : IsOpen U) (p : DirichletData P) (F : H σ) :
    DifferentiableOn ℂ (p165_l30 P F) U := by
  obtain ⟨G,m,t⟩ := mem_closure_iff_seq_limit.mp
    (show F.val ∈ closure (traces σ : Set (TraceL2 σ)) from F.property)
  let V (j) : H σ := ⟨G j,(traces σ).le_topologicalClosure (m j)⟩
  have d (j) : DifferentiableOn ℂ (p165_l30 P (V j)) U := by
    obtain ⟨f,h,e⟩ := m j
    exact h.1.congr (fun _ hx => p165_l37 o p h e hx)
  apply joint o
  refine holo_limit (F := fun j => p165_l30 P (V j)) (p := atTop) o ?_
    (fun j => of_joint o (d j))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact o]
  intro K s k
  obtain ⟨M,b⟩ := k.exists_bound_of_continuousOn ((riesz_cont P p.1).mono s)
  have h : Tendsto (fun j => M * dist (G j) F.val) atTop (𝓝 0) := by
    simpa using (t.dist (tendsto_const_nhds (x := F.val))).const_mul M
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj
  intro z hz
  rw [dist_comm,dist_eq_norm_sub,p165_l42,p165_l42,← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans_lt
  change M * dist (G j) F.val < ε at hj
  rw [dist_eq_norm_sub] at hj
  exact (mul_le_mul_of_nonneg_right (b z hz) (norm_nonneg _)).trans_lt hj
abbrev HolomorphicHardyExtension := @p166_l13

-- Keep boundary arguments typed; no joint value on the boundary square.
def p166_l26 (P : Space n → TraceL2 σ) :
    (U × Surface U) ⊕ (Surface U × U) → ℂ
  | .inl (z,w) => p166_l03 P z w
  | .inr (w,z) => conj (p166_l03 P z w)
abbrev SzegoBoundaryFaces := @p166_l26

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
