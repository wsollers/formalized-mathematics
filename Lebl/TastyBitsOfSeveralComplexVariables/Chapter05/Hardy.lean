import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dimensions
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Set MeasureTheory Complex Filter Metric
open scoped ComplexConjugate InnerProductSpace Topology

variable {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}
abbrev Surface (U : Set (Space n)) := ↥(frontier U)
abbrev TraceL2 {U : Set (Space n)} (σ : Measure (Surface U)) := Lp ℂ 2 σ
variable (σ : Measure (Surface U))

def p165_l15 (U : Set (Space n)) : Set (Space n → ℂ) :=
  {f | DifferentiableOn ℂ f U ∧ ContinuousOn f (closure U)}
abbrev DiscAlgebraOn := @p165_l15

theorem p165_l17 [IsFiniteMeasure σ] (b : Bornology.IsBounded U) (h : f ∈ p165_l15 U) :
    Continuous (fun x : Surface U => f x) ∧ MemLp (fun x : Surface U => f x) 2 σ := by
  have c : Continuous (fun x : Surface U => f x) :=
    h.2.comp_continuous continuous_subtype_val (fun x => frontier_subset_closure x.property)
  obtain ⟨C,t⟩ := b.isCompact_closure.exists_bound_of_continuousOn h.2
  exact ⟨c,MemLp.of_bound c.aestronglyMeasurable C
    (Eventually.of_forall fun x => t x (frontier_subset_closure x.property))⟩
abbrev SquareIntegrableTrace := @p165_l17

def traces : Submodule ℂ (TraceL2 σ) where
  carrier := {F | ∃ f ∈ p165_l15 U, (fun x : Surface U => f x) =ᵐ[σ] F}
  zero_mem' := ⟨0,⟨differentiableOn_const 0,continuousOn_const⟩,(Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro F G ⟨f,d,e⟩ ⟨g,h,t⟩
    exact ⟨f+g,⟨d.1.add h.1,d.2.add h.2⟩,(e.add t).trans (Lp.coeFn_add F G).symm⟩
  smul_mem' := by
    rintro c F ⟨f,d,e⟩
    refine ⟨c • f,⟨d.1.const_smul c,continuousOn_const.smul d.2⟩,?_⟩
    filter_upwards [e,Lp.coeFn_smul c F] with x hx he
    simp [hx,he]

def p165_l18 := (traces σ).topologicalClosure
abbrev Hardy := @p165_l18
abbrev H := ↥(p165_l18 σ)

instance hardyComplete : CompleteSpace (H σ) := by
  unfold H p165_l18
  infer_instance

theorem p165_l20 (F G : H σ) :
    ⟪G,F⟫_ℂ = ∫ x, F.val x * conj (G.val x) ∂σ := by
  change ⟪G.val,F.val⟫_ℂ = _
  simp only [L2.inner_def,RCLike.inner_apply]
abbrev BoundaryInnerProduct := @p165_l20

def trace [IsFiniteMeasure σ] (b : Bornology.IsBounded U) (h : f ∈ p165_l15 U) : H σ :=
  let m := (p165_l17 σ b h).2
  ⟨m.toLp _,(traces σ).le_topologicalClosure ⟨f,h,m.coeFn_toLp.symm⟩⟩

theorem exercise_5_3_2 [NeZero n] [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (u : Chapter00.p006_l08 U) (b : Bornology.IsBounded U) : ¬ Module.Finite ℂ (H σ) := by
  classical
  let t (x : Space n) := x 0
  let g (j : ℕ) (x : Space n) := t x ^ j
  have d (j) : Differentiable ℂ (g j) := by unfold g t; fun_prop
  have a (j) : g j ∈ p165_l15 U := ⟨(d j).differentiableOn,(d j).continuous.continuousOn⟩
  let v (j) := trace σ b (a j)
  intro fin
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  apply linearIndependent_iff'.mpr
  intro s c e
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X^j
  let F (x : Space n) := ∑ j ∈ s, c j * g j x
  have df : Differentiable ℂ F := by unfold F g t; fun_prop
  have zero : (fun x : Surface U => F x) =ᵐ[σ] 0 := by
    have z : ∑ j ∈ s, c j • (v j).val = 0 := by
      simpa using congrArg (p165_l18 σ).subtype e
    have r : ∀ᵐ x ∂σ, ∀ j, (c j • (v j).val : TraceL2 σ) x = c j * g j x := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [Lp.coeFn_smul (c j) (v j).val,(p165_l17 σ b (a j)).2.coeFn_toLp]
        with x hx h
      exact hx.trans (congrArg (c j * ·) h)
    have l := Lp.coeFn_fun_finsetSum s (fun j => c j • (v j).val)
    rw [z] at l
    filter_upwards [l,r,Lp.coeFn_zero ℂ 2 σ] with x hx h k
    simpa only [h,F] using hx.symm.trans k
  have eq := Measure.eq_of_ae_eq zero (df.continuous.comp continuous_subtype_val) continuous_const
  have vanish : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    apply (infinite_coordinate u 0).mono
    rintro _ ⟨x,hx,rfl⟩
    have z := Complex.norm_le_of_forall_mem_frontier_norm_le b df.diffContOnCl
      (C := 0) (fun y hy => by rw [show F y = 0 from congrFun eq ⟨y,hy⟩,norm_zero])
      (subset_closure hx)
    change P.eval (x 0) = 0
    simpa [P,F,g,t,Polynomial.eval_finsetSum] using norm_le_zero_iff.mp z
  intro i hi
  simpa [P,Polynomial.coeff_sum,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hi]
    using congrArg (fun Q => Polynomial.coeff Q i) vanish
abbrev InfiniteHardySpace := @exercise_5_3_2

-- P z represents the conjugate of the density. No choice of a pointwise
-- version on a null set affects the functional or its Riesz vector.
variable {σ} (P : Space n → TraceL2 σ)

def p165_l30 (F : H σ) (z : Space n) :=
  ∫ x, F.val x * conj (P z x) ∂σ
abbrev PoissonIntegral := @p165_l30

def p165_l39 (z : Space n) : H σ →L[ℂ] ℂ :=
  (innerSL ℂ (P z)).comp (p165_l18 σ).subtypeL
abbrev PoissonFunctional := @p165_l39

def p165_l41 (z : Space n) : H σ :=
  (InnerProductSpace.toDual ℂ (H σ)).symm (p165_l39 P z)
abbrev HardyEvaluationVector := @p165_l41

theorem p165_l42 (F : H σ) (z : Space n) :
    p165_l30 P F z = ⟪p165_l41 P z,F⟫_ℂ := by
  rw [p165_l41,InnerProductSpace.toDual_symm_apply]
  change _ = ⟪P z,F.val⟫_ℂ
  simp only [p165_l30,L2.inner_def,RCLike.inner_apply]
abbrev HardyRieszIdentity := @p165_l42

def p166_l03 (z : Space n) (x : Surface U) := conj ((p165_l41 P z).val x)
abbrev SzegoBoundaryKernel := @p166_l03

theorem p166_l08 (F : H σ) (z : Space n) :
    p165_l30 P F z = ∫ x, F.val x * p166_l03 P z x ∂σ := by
  rw [p165_l42,p165_l20]
  rfl
abbrev SzegoReproduction := @p166_l08

def p166_l16 (z w : Space n) := ⟪p165_l41 P z,p165_l41 P w⟫_ℂ
abbrev InteriorSzegoKernel := @p166_l16

theorem p166_l24 (z w : Space n) :
    conj (p166_l16 P z w) = p166_l16 P w z ∧
    p166_l16 P z w = conj (p165_l30 P (p165_l41 P z) w) := by
  simp only [p166_l16,p165_l42,inner_conj_symm,and_self]
abbrev HermitianSzegoExtension := @p166_l24

lemma riesz_cont (c : ContinuousOn P U) : ContinuousOn (p165_l41 P) U := by
  have a : ContinuousOn (p165_l39 P) U := by
    unfold p165_l39
    exact (continuousOn_iff_continuous_restrict.mpr (by
      have t := continuousOn_iff_continuous_restrict.mp c
      change Continuous (fun x : U => ((innerSL ℂ) (U.restrict P x)).comp (p165_l18 σ).subtypeL)
      fun_prop))
  exact (InnerProductSpace.toDual ℂ (H σ)).symm.continuous.comp_continuousOn a

theorem equation_5_2 {ι : Type*} (c : ContinuousOn P U) (b : HilbertBasis ι ℂ (H σ))
    {K : Set (Space n × Space n)} (k : IsCompact K) (s : K ⊆ U ×ˢ U) :
    (∀ z ∈ U, ∀ w ∈ U,
      HasSum (fun i => p165_l30 P (b i) z * conj (p165_l30 P (b i) w)) (p166_l16 P z w)) ∧
    TendstoUniformlyOn (fun t : Finset ι => fun p : Space n × Space n =>
      ∑ i ∈ t, p165_l30 P (b i) p.1 * conj (p165_l30 P (b i) p.2))
        (fun p => p166_l16 P p.1 p.2) atTop K := by
  have a := riesz_cont P c
  simp only [p165_l42,p166_l16]
  exact ⟨fun z _ w _ => p163_l75 b (p165_l41 P) z w,
    p164_l43 b k (a.mono (image_subset_iff.mpr (fun _ h => (s h).1)))
      (a.mono (image_subset_iff.mpr (fun _ h => (s h).2)))⟩
abbrev SzegoBasisExpansion := @equation_5_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
