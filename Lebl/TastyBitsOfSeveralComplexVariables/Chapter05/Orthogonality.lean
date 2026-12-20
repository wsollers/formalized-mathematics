import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.BallPolynomials
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Martinelli
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Metric Set Filter Complex
open scoped Topology Real InnerProductSpace ComplexConjugate Pointwise
variable {n : ℕ} {t : Space n} {i j : MultiIndex n}

private lemma separate (h : i ≠ j) :
    ∃ t : Space n, (∀ k, ‖t k‖ = 1) ∧ p018_l35 t i ≠ p018_l35 t j := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  have e : ∃ u : ℂ, ‖u‖ = 1 ∧ u^(i k) ≠ u^(j k) := by
    by_contra! he
    let P : Polynomial ℂ := Polynomial.X^(i k) - Polynomial.X^(j k)
    have zero : P = 0 := by
      apply P.eq_zero_of_infinite_isRoot
      apply ((Ioc_infinite Real.two_pi_pos).image
        (Chapter00.p011_l03 0 zero_lt_one).2.1).mono
      rintro _ ⟨s,_,rfl⟩
      have a : ‖circleMap 0 1 s‖ = 1 := by
        simpa [mem_sphere] using circleMap_mem_sphere (0:ℂ) zero_le_one s
      change P.eval _ = 0
      simp [P,he _ a]
    simpa [P,Polynomial.coeff_X_pow,hk,Ne.symm hk] using
      congrArg (fun Q => Polynomial.coeff Q (i k)) zero
  obtain ⟨u,p,q⟩ := e
  let t : Space n := fun l => if l = k then u else 1
  have a (α : MultiIndex n) : p018_l35 t α = u^(α k) := by
    rw [p018_l35,Finset.prod_eq_single k]
    · simp [t]
    · exact fun l _ h => by simp [t,h]
    simp
  exact ⟨t,fun l => by by_cases h : l = k <;> simp [t,h,p],by rwa [a,a]⟩

private lemma cancel_phase {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (x : X → Space n) (h : i ≠ j)
    (inv : ∀ t : Space n, (∀ k, ‖t k‖ = 1) → ∀ g : Space n → ℂ,
      (∫ y, g (t * x y) ∂μ) = ∫ y, g (x y) ∂μ) :
    (∫ y, p018_l35 (x y) i * conj (p018_l35 (x y) j) ∂μ) = 0 := by
  obtain ⟨t,p,q⟩ := separate h
  have a (z : Space n) (k) : p018_l35 (t*z) k = p018_l35 t k * p018_l35 z k := by
    simp [p018_l35,mul_pow,Finset.prod_mul_distrib]
  have e := inv t p (fun z => p018_l35 z i * conj (p018_l35 z j))
  simp only [a,map_mul,mul_mul_mul_comm (p018_l35 t i) _ (conj (p018_l35 t j)),
    integral_const_mul] at e
  have v : p018_l35 t j * conj (p018_l35 t j) = 1 := by
    rw [(Chapter00.p006_l28 _).1,p018_l40]; simp [p]
  have d : p018_l35 t i * conj (p018_l35 t j) ≠ 1 := fun l =>
    q (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one v) (l.trans v.symm))
  exact (mul_eq_zero.mp (show (p018_l35 t i * conj (p018_l35 t j)-1) *
    (∫ y, p018_l35 (x y) i * conj (p018_l35 (x y) j) ∂μ) = 0 by
      rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr d)

private def turnOne (u : ℂ) (p : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  left_inv z := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [p]; exact one_ne_zero)) z
  right_inv z := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [p]; exact one_ne_zero)) z
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [Complex.real_smul,mul_left_comm]
  norm_map' _ := by simp [norm_mul,p]

theorem p164_l72 (h : i ≠ j) : ⟪bulkMono i,bulkMono j⟫_ℂ = 0 := by
  have o := (complete_ball n).1.1
  rw [p160_l48]
  refine (setIntegral_congr_fun o.measurableSet (show EqOn _
    (fun x => p018_l35 x j * conj (p018_l35 x i)) (UnitBall n) from
    fun _ hx => by rw [bulkMono_eval j hx,bulkMono_eval i hx])).trans ?_
  apply cancel_phase id (Ne.symm h)
  intro t p g
  have a : MeasurePreserving (fun x : Space n => t*x) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (f := fun k => ⇑(turnOne (t k) (p k))) (fun k => (turnOne _ (p k)).measurePreserving)
  have iso : Isometry (fun x : Space n => t*x) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_pi_def,dist_pi_def]
    have a (k) : nndist ((t*x) k) ((t*y) k) = nndist (x k) (y k) :=
      (turnOne _ (p k)).isometry.nndist_eq _ _
    simp only [a]
  have eq : (fun x : Space n => t*x) ⁻¹' UnitBall n = UnitBall n := by
    ext x
    simp [UnitBall,p014_l16,p014_l09,p013_l45,norm_mul,p]
  simpa only [eq,id_eq] using! a.setIntegral_preimage_emb iso.isClosedEmbedding.measurableEmbedding
    g (UnitBall n)
abbrev BallMonomialOrthogonality := @p164_l72

private lemma mono_nonzero (i : MultiIndex n) : ∃ x ∈ UnitBall n, p018_l35 x i ≠ 0 := by
  have m : (0:Space n) ∈ UnitBall n := mem_ball_euclid.mpr (by simp [mem_ball])
  obtain ⟨x,h,t⟩ := Chapter02.larger_corner (complete_ball n) m
  exact ⟨x,h,Finset.prod_ne_zero_iff.mpr fun k _ =>
    pow_ne_zero _ (norm_pos_iff.mp ((norm_nonneg _).trans_lt (t k)))⟩

def normalizedBasis {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (u : MultiIndex n → X) (ortho : Pairwise (fun i j => ⟪u i,u j⟫_ℂ = 0))
    (ne : ∀ i, u i ≠ 0) (dense : (Submodule.span ℂ (range u)).topologicalClosure = ⊤) :
    HilbertBasis (MultiIndex n) ℂ X := by
  let c (i : MultiIndex n) := ‖u i‖
  have p (i) : 0 < c i := norm_pos_iff.mpr (ne i)
  let v (i) := (c i : ℂ)⁻¹ • u i
  have a : Orthonormal ℂ v := by
    constructor
    · intro i
      unfold v; rw [norm_smul,norm_inv,norm_real,Real.norm_of_nonneg (p i).le]
      exact inv_mul_cancel₀ (p i).ne'
    intro i j h
    unfold v; rw [inner_smul_left,inner_smul_right,ortho h,mul_zero,mul_zero]
  have d : ⊤ ≤ (Submodule.span ℂ (range v)).topologicalClosure := by
    rw [← dense]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := Submodule.smul_mem (Submodule.span ℂ (range v)) (c i : ℂ)
      (Submodule.subset_span (mem_range_self i))
    unfold v at h
    rwa [smul_inv_smul₀ (by exact_mod_cast (p i).ne' : (c i : ℂ) ≠ 0)] at h
  exact HilbertBasis.mk a d

lemma normalizedBasis_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (u : MultiIndex n → X) (ortho : Pairwise (fun i j => ⟪u i,u j⟫_ℂ = 0))
    (ne : ∀ i, u i ≠ 0) (dense : (Submodule.span ℂ (range u)).topologicalClosure = ⊤)
    (i : MultiIndex n) :
    normalizedBasis u ortho ne dense i = (‖u i‖:ℂ)⁻¹ • u i := by
  simp only [normalizedBasis,HilbertBasis.coe_mk]

lemma bulkMono_ne (i : MultiIndex n) : bulkMono i ≠ 0 := by
  obtain ⟨x,hx,e⟩ := mono_nonzero i
  intro h
  apply e
  rw [← bulkMono_eval i hx,← reproduces (complete_ball n).1.1 hx,h,inner_zero_right]

theorem exercise_5_2_9 (n : ℕ) :
    (∀ i : MultiIndex n, 0 < ‖bulkMono i‖) ∧
      ∃ b : HilbertBasis (MultiIndex n) ℂ (A (UnitBall n)),
        ∀ i, ∀ x ∈ UnitBall n, rep (b i) x = p018_l35 x i / ‖bulkMono i‖ := by
  let o := (complete_ball n).1.1
  letI := lemma_5_2_1_complete o
  refine ⟨fun i => norm_pos_iff.mpr (bulkMono_ne i),normalizedBasis bulkMono
    (fun _ _ h => p164_l72 h) bulkMono_ne (exercise_5_2_9_dense n),fun i x hx => ?_⟩
  rw [normalizedBasis_apply,← reproduces o hx,inner_smul_right,reproduces o hx,
    bulkMono_eval i hx,div_eq_inv_mul]
abbrev NormalizedBallMonomials := exercise_5_2_9

abbrev Sphere (n : ℕ) := ↥(sphere (0:E n) 1)

def unitHomeo (n : ℕ) : Surface (UnitBall n) ≃ₜ Sphere n :=
  (euclid n).toHomeomorph.subtype (p := fun x => x ∈ frontier (UnitBall n))
    (q := fun x => x ∈ sphere 0 1) (fun x => by
      change x ∈ frontier (UnitBall n) ↔ euclid n x ∈ sphere 0 1
      rw [p034_l16,mem_sphere,dist_zero_right,norm_euclid])

def surfaceArea (n : ℕ) : Measure (Surface (UnitBall n)) :=
  (volume : Measure (E n)).toSphere.map (unitHomeo n).symm

instance finiteArea (n : ℕ) : IsFiniteMeasure (surfaceArea n) := by
  unfold surfaceArea
  infer_instance

instance fullArea (n : ℕ) : (surfaceArea n).IsOpenPosMeasure :=
  (unitHomeo n).symm.continuous.isOpenPosMeasure_map (unitHomeo n).symm.surjective

private def rotation (p : ∀ k, ‖t k‖ = 1) : E n ≃ₗᵢ[ℝ] E n where
  toFun x := euclid n (t * (euclid n).symm x)
  invFun x := euclid n (t⁻¹ * (euclid n).symm x)
  left_inv x := by
    ext k
    exact (turnOne _ (p k)).left_inv (x k)
  right_inv x := by
    ext k
    exact (turnOne _ (p k)).right_inv (x k)
  map_add' _ _ := by simp [mul_add]
  map_smul' r x := by
    ext k
    exact (turnOne _ (p k)).map_smul r (x k)
  norm_map' x := by
    change ‖euclid n (t * (euclid n).symm x)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [p013_l45,norm_mul,p,euclid]

private lemma sphere_preserved (R : E n ≃ₗᵢ[ℝ] E n) (g : Sphere n → ℂ) :
    (∫ x : Sphere n, g ⟨R x,by simpa [mem_sphere] using x.property⟩
      ∂(volume : Measure (E n)).toSphere) = ∫ x, g x ∂(volume : Measure (E n)).toSphere := by
  let T : Sphere n → Sphere n := fun x => ⟨R x,by simpa [mem_sphere] using x.property⟩
  have iso : Isometry T := Isometry.of_dist_eq (fun x y => R.isometry.dist_eq x y)
  have mp : MeasurePreserving T (volume : Measure (E n)).toSphere
      (volume : Measure (E n)).toSphere := by
    refine ⟨iso.continuous.measurable,?_⟩
    ext S hS
    rw [Measure.map_apply iso.continuous.measurable hS,
      Measure.toSphere_apply' _ (iso.continuous.measurable hS),Measure.toSphere_apply' _ hS]
    have e : Ioo (0:ℝ) 1 • (Subtype.val '' (T ⁻¹' S)) =
        R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S)) := by
      ext x
      constructor
      · rintro ⟨a,ha,_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨a,ha,R y,⟨T y,hy,rfl⟩,(R.map_smul a y).symm⟩
      intro hx
      change R x ∈ Ioo (0:ℝ) 1 • (Subtype.val '' S) at hx
      obtain ⟨a,ha,_,⟨y,hy,rfl⟩,e⟩ := hx
      let w : Sphere n := ⟨R.symm y,by simpa [mem_sphere] using y.property⟩
      have id : T w = y := Subtype.ext (R.apply_symm_apply y)
      exact ⟨a,ha,_,⟨w,show T w ∈ S by rwa [id],rfl⟩,
        R.injective (by rw [map_smul,show R w = y.val from R.apply_symm_apply _]; exact e)⟩
    rw [e,R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]
  exact mp.integral_comp iso.isClosedEmbedding.measurableEmbedding g

theorem exercise_5_3_1 (n : ℕ) [NeZero n] :
    Pairwise (fun i j => ⟪edgeMono (surfaceArea n) i,edgeMono (surfaceArea n) j⟫_ℂ = 0) ∧
    (∀ i, edgeMono (surfaceArea n) i ≠ 0) ∧
    (Submodule.span ℂ (range (edgeMono (surfaceArea n)))).topologicalClosure = ⊤ := by
  let σ := surfaceArea n
  refine ⟨?_,?_,exercise_5_3_1_dense _⟩
  · intro i j h
    rw [p165_l20]
    refine (integral_congr_ae (show _ =ᵐ[σ] fun x : Surface (UnitBall n) =>
      p018_l35 x.val j * conj (p018_l35 x.val i) from ?_)).trans ?_
    · filter_upwards [edgeMono_eval σ i,edgeMono_eval σ j] with x hi hj
      rw [hi,hj]
    apply cancel_phase Subtype.val (Ne.symm h)
    intro t p g
    have e := (unitHomeo n).symm.measurableEmbedding
    rw [show σ = (volume : Measure (E n)).toSphere.map (unitHomeo n).symm from rfl,
      e.integral_map,e.integral_map]
    exact sphere_preserved (rotation p) (fun y => g ((unitHomeo n).symm y).val)
  intro i h
  obtain ⟨x,hx,ne⟩ := mono_nonzero i
  have a := edgeMono_eval σ i
  rw [show edgeMono σ i = 0 from h] at a
  have zero : (fun x : Surface (UnitBall n) => p018_l35 x.val i) =ᵐ[σ] 0 :=
    (EventuallyEq.symm a).trans (Lp.coeFn_zero _ _ _)
  have z := Measure.eq_of_ae_eq zero
    (p165_l17 σ (p039_l08 n).2.1 (mono_regular i)).1 continuous_const
  exact ne (norm_le_zero_iff.mp (Complex.norm_le_of_forall_mem_frontier_norm_le
    (p039_l08 n).2.1 (show DiffContOnCl ℂ (fun y => p018_l35 y i) (UnitBall n) from
      ⟨(mono_regular i).1,(mono_regular i).2⟩) (C := 0) (fun y hy => by
        rw [show p018_l35 y i = 0 from congrFun z ⟨y,hy⟩,norm_zero]) (subset_closure hx)))
abbrev OrthogonalHardyMonomials := @exercise_5_3_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
