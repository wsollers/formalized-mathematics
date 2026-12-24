import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Lines
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def p069_l57 (x : E × ℂ) : E × ℂ :=
  ((1 - x.2)⁻¹ • x.1, I * ((1 + x.2) / (1 - x.2)))
abbrev SphereCoordinates := @p069_l57

def inverseChart (y : E × ℂ) : E × ℂ :=
  ((2 * I / (y.2 + I)) • y.1, (y.2 - I) / (y.2 + I))

private lemma forward_nonzero {w : ℂ} (hw : w ≠ 1) :
    I * ((1+w)/(1-w)) + I ≠ 0 := by
  rw [show I * ((1+w)/(1-w)) + I = 2 * I / (1-w) by
    field_simp [sub_ne_zero.mpr (Ne.symm hw)]; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.mpr (Ne.symm hw))

private lemma backward_nonzero {w : ℂ} (hw : w ≠ -I) :
    1 - (w-I)/(w+I) ≠ 0 := by
  have e := mt eq_neg_of_add_eq_zero_left hw
  rw [show 1 - (w-I)/(w+I) = 2 * I / (w+I) by field_simp [e]; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) e

theorem exercise_2_3_11 :
    let A := {x : E × ℂ | x.2 ≠ 1}
    let B := {y : E × ℂ | y.2 ≠ -I}
    IsOpen A ∧ IsOpen B ∧ DifferentiableOn ℂ p069_l57 A ∧
    DifferentiableOn ℂ inverseChart B ∧ MapsTo p069_l57 A B ∧
    MapsTo inverseChart B A ∧ LeftInvOn inverseChart p069_l57 A ∧
    LeftInvOn p069_l57 inverseChart B := by
  dsimp only
  refine ⟨isOpen_ne_fun continuous_snd continuous_const,
    isOpen_ne_fun continuous_snd continuous_const,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have d : 1 - x.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    unfold p069_l57
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · intro x hx
    have d : x.2 + I ≠ 0 := mt eq_neg_of_add_eq_zero_left hx
    unfold inverseChart
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · intro x hx e
    exact forward_nonzero (w := x.2) hx (eq_neg_iff_add_eq_zero.mp e)
  · intro x hx e
    exact backward_nonzero (w := x.2) hx (sub_eq_zero.mpr (Eq.symm e))
  · rintro ⟨x,w⟩ (h : w ≠ 1)
    have a := forward_nonzero h
    have b := sub_ne_zero.mpr (Ne.symm h)
    apply Prod.ext
    · simp only [p069_l57,inverseChart,smul_smul]
      convert one_smul ℂ x using 2
      field_simp [a,b,I_ne_zero]; ring
    · simp only [p069_l57,inverseChart]
      field_simp [a,b,I_ne_zero]; ring
  · rintro ⟨x,w⟩ (h : w ≠ -I)
    have a := backward_nonzero h
    have b : w + I ≠ 0 := mt eq_neg_of_add_eq_zero_left h
    apply Prod.ext
    · simp only [p069_l57,inverseChart,smul_smul]
      convert one_smul ℂ x using 2
      field_simp [a,b,I_ne_zero]; ring
    · simp only [p069_l57,inverseChart]
      field_simp [a,b,I_ne_zero]; ring
abbrev CayleyBiholomorphism := @exercise_2_3_11

theorem example_2_3_7 (x : E) (w : ℂ) (h : w ≠ 1) :
    p069_l57 ((0 : E), -1) = (0,0) ∧
    (‖x‖^2 + ‖w‖^2 = 1 ↔ (p069_l57 (x,w)).2.im = ‖(p069_l57 (x,w)).1‖^2) ∧
    (‖x‖^2 + ‖w‖^2 < 1 ↔ ‖(p069_l57 (x,w)).1‖^2 < (p069_l57 (x,w)).2.im) := by
  have d : 0 < ‖1-w‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)) _
  have e : (p069_l57 (x,w)).2.im = (1 - ‖w‖^2) / ‖1-w‖^2 := by
    simp only [p069_l57,I_mul_im,div_re,normSq_eq_norm_sq,add_re,sub_re,add_im,
      sub_im,one_re,one_im]
    rw [← normSq_eq_norm_sq w,normSq_apply]; ring
  have f : ‖(p069_l57 (x,w)).1‖^2 = ‖x‖^2 / ‖1-w‖^2 := by
    simp only [p069_l57,norm_smul,norm_inv,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
  rw [e,f,div_lt_div_iff_of_pos_right d,div_left_inj' d.ne']
  exact ⟨by simp [p069_l57],by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith⟩
abbrev LewyHalfSpace := @example_2_3_7

section SphereLevi

open Chapter01 Metric InnerProductSpace Filter
open scoped ContDiff ComplexConjugate
variable {n : ℕ}

private lemma normSquareMixed {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x u v : X) : p066_l90 (fun y => ‖y‖^2) x u v = inner ℂ u v := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  have eq : fderiv ℝ (fun y : X => ‖y‖^2) = fderiv ℝ radial := by
    funext y
    unfold radial
    rw [fderiv_sub_const]
  have h (a b : X) : p058_l58 (fun y => ‖y‖^2) x a b = 2 * (inner ℂ a b).re := by
    unfold p058_l58
    rw [eq]
    exact radial_hess x a b
  apply Complex.ext <;>
    simp [p066_l90,p067_l08,p063_l03,h,inner_smul_left,inner_smul_right] <;> ring

def sphereHeight (x : Space n × ℝ) := ‖euclid n x.1‖^2

private lemma sphereMixed (v w : Space n) :
    p066_l90 (fun z => sphereHeight (z,0)) 0 v w = inner ℂ (euclid n v) (euclid n w) := by
  let e := euclid n
  have smooth : ContDiffAt ℝ 2 (fun z => ‖z‖^2) (e 0) := contDiffAt_id.norm_sq ℂ
  have chain := mixedHessianChain (f := e) (e.contDiff.contDiffAt (x := 0)) smooth v w
  rw [e.fderiv,normSquareMixed] at chain
  exact chain

private lemma sphereGraph (n : ℕ) :
    let r := graphDefiner (sphereHeight (n := n))
    let U := negativeRegion r
    p054_l25 U ∧ oriented ∞ U 0 r ∧
      p064_l110 r 0 = {v | v.2 = 0} ∧
      (∀ v w, p066_l90 r 0 (v,0) (w,0) = inner ℂ (euclid n v) (euclid n w)) ∧
      complexHessianMatrix (fun z => sphereHeight (z,0)) 0 = (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      definition_2_3_5 true U 0 := by
  intro r U
  have smooth : ContDiff ℝ ∞ r :=
    (((euclid n).contDiff.restrict_scalars ℝ).comp contDiff_fst).norm_sq ℂ |>.sub
      (imCLM.contDiff.comp contDiff_snd)
  have ne (x) (_ : r x = 0) : fderiv ℝ r x ≠ 0 := by
    have path : HasDerivAt (fun t : ℝ => x + t • ((0,I) : Space n × ℂ)) (0,I) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0,I) : Space n × ℂ)).const_add x
    have first := (smooth.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 path (by simp)
    have slope : HasDerivAt (fun t : ℝ => r (x + t • (0,I))) (-1) 0 := by
      have shift (t : ℝ) : r (x + t • (0,I)) = r x - t := by
        simp [r,graphDefiner,sphereHeight,Complex.real_smul]
        ring
      simpa only [shift] using (hasDerivAt_id' (0:ℝ)).const_sub (r x)
    intro bad
    have eq := first.unique slope
    simp [bad] at eq
  obtain ⟨boundary,levels⟩ := regularNegativeRegion smooth ne
  have equation := (levels 0).2 (by simp [r,graphDefiner,sphereHeight])
  let L := ((euclid n).toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.fst ℝ (Space n) ℝ)
  have flat : fderiv ℝ sphereHeight (0 : Space n × ℝ) = 0 := by
    have d := (L.hasFDerivAt (x := 0)).norm_sq
    change fderiv ℝ (fun x => ‖L x‖^2) 0 = _
    rw [d.fderiv]
    simp
  obtain ⟨tangent,block,_,_⟩ :=
    p069_l11 boundary equation (L.contDiff.contDiffAt.norm_sq ℂ) flat
  have identity (v w) : p066_l90 r 0 (v,0) (w,0) = inner ℂ (euclid n v) (euclid n w) :=
    (block v w).trans (sphereMixed v w)
  refine ⟨boundary,equation,tangent,identity,?_,boundary,r,equation,?_⟩
  · ext i j
    rw [complexHessianMatrix,Matrix.of_apply,sphereMixed]
    have single (k : Fin n) : euclid n (Pi.single k 1) = EuclideanSpace.single k 1 := by
      ext l
      simp [euclid,PiLp.single_apply]
    rw [single,EuclideanSpace.inner_single_left]
    simp [euclid,Matrix.one_apply]
  · rintro ⟨⟨v,w⟩,h⟩ nz
    rw [tangent] at h
    change w = 0 at h
    subst w
    have nonzero : euclid n v ≠ 0 := fun hv => nz
      (Prod.ext ((euclid n).map_eq_zero_iff.mp hv) rfl)
    change 0 < (p066_l90 r 0 (v,0) (v,0)).re
    rw [identity,inner_self_eq_norm_sq_to_K]
    simpa [← Complex.ofReal_pow] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nonzero)

-- Apply the invariance calculation to the actual local chart. Its
-- inverse differentiates to a left inverse at the chosen point.
private lemma sphereChartTest {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] {F : (Space n × ℂ) ≃L[ℂ] X} {p : X}
    (pole : F (0,-1) = p) {r : Space n × ℂ → ℝ}
    (regular : ContDiffAt ℝ 2 r 0) (positive : leviTest true r 0) :
    leviTest true (r ∘ p069_l57 ∘ F.symm) p := by
  let chart := p069_l57 ∘ F.symm
  let back := F ∘ inverseChart
  have base : F.symm p = (0,-1) := by rw [← pole,F.symm_apply_apply]
  have image : chart p = 0 := by simp [chart,base,p069_l57,Prod.mk_zero_zero]
  have smooth : ContDiffAt ℂ 2 chart p := by
    have denom : 1 - (F.symm p).2 ≠ 0 := by rw [base]; norm_num
    unfold chart Function.comp p069_l57
    fun_prop (disch := assumption)
  obtain ⟨a,b,_,db,m,_,left,_⟩ := exercise_2_3_11 (E := Space n)
  have ok : (F.symm p).2 ≠ 1 := by rw [base]; norm_num
  have inverse : back ∘ chart =ᶠ[nhds p] id := by
    filter_upwards [F.symm.continuous.continuousAt.preimage_mem_nhds (a.mem_nhds ok)]
      with x hx
    exact (congrArg F (left hx)).trans (F.apply_symm_apply x)
  have diff : DifferentiableAt ℂ back (chart p) :=
    F.differentiableAt.comp _ (db.differentiableAt (b.mem_nhds (m ok)))
  have jet := (diff.hasFDerivAt.comp p
    (smooth.differentiableAt (by norm_num)).hasFDerivAt).fderiv.symm.trans
    (inverse.fderiv_eq (𝕜 := ℂ))
  rw [fderiv_id] at jet
  have inj : Function.Injective (fderiv ℂ chart p).toLinearMap := by
    intro x y eq
    change fderiv ℂ chart p x = fderiv ℂ chart p y at eq
    have recover (v : X) : fderiv ℂ back (chart p) (fderiv ℂ chart p v) = v :=
      DFunLike.congr_fun jet v
    exact (recover x).symm.trans ((congrArg _ eq).trans (recover y))
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    F.symm.toLinearEquiv.finrank_eq).mp inj
  let D := LinearEquiv.ofBijective (fderiv ℂ chart p).toLinearMap ⟨inj,surj⟩
  have atImage : ContDiffAt ℝ 2 r (chart p) := by rwa [image]
  have pull := ((p071_l207 smooth atImage).2 D (fun _ => rfl)).2.2 true
  exact pull.mpr (by rwa [image])

-- The frame takes the south pole to the prescribed boundary point.
-- Its inverse followed by the Cayley map therefore gives the desired
-- coordinates there, with the same quadratic graph in every case.
theorem p070_l10 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] (dim : Module.finrank ℂ X = n+1)
    {p : X} (hp : p ∈ sphere (0:X) 1) :
    let r := graphDefiner (sphereHeight (n := n))
    let U := negativeRegion r
    (∃ F : (Space n × ℂ) ≃L[ℂ] X, (∀ z, ‖F z‖^2 = ‖euclid n z.1‖^2 + ‖z.2‖^2) ∧
      F (0,-1) = p ∧ p069_l57 (F.symm p) = 0 ∧ leviTest true (r ∘ p069_l57 ∘ F.symm) p ∧
      ∀ x : X, (F.symm x).2 ≠ 1 →
        (x ∈ sphere (0:X) 1 ↔ r (p069_l57 (F.symm x)) = 0) ∧
        (x ∈ ball (0:X) 1 ↔ p069_l57 (F.symm x) ∈ U)) ∧
    p054_l25 U ∧ oriented ∞ U 0 r ∧ p064_l110 r 0 = {v | v.2 = 0} ∧
    (∀ v w, p066_l90 r 0 (v,0) (w,0) = inner ℂ (euclid n v) (euclid n w)) ∧
    complexHessianMatrix (fun z => sphereHeight (z,0)) 0 = (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    definition_2_3_5 true U 0 ∧ p066_l69 true (ball (0:X) 1) := by
  intro r U
  obtain ⟨boundary,equation,tangent,form,identity,strong⟩ := sphereGraph n
  refine ⟨?_,boundary,equation,tangent,form,identity,strong,p067_l03.1⟩
  rw [mem_sphere,dist_zero_right] at hp
  obtain ⟨F,lengths,axis,_⟩ := inwardUnitaryFrame dim ((-I) • p) (by simp [norm_smul,hp])
  have pole : F (0,-1) = p := by
    have eq := congrArg (I • ·) axis
    rw [← map_smul] at eq
    simpa [smul_smul] using eq
  obtain ⟨_,g,definer,test⟩ := strong
  have positive := ((proposition_2_3_6 definer equation).2.2.2 true).mp test
  have regular : ContDiffAt ℝ 2 r 0 :=
    (local_data equation.1).1.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨F,lengths,pole,?_,sphereChartTest pole regular positive,?_⟩
  · rw [← pole,F.symm_apply_apply]
    simp [p069_l57,Prod.mk_zero_zero]
  intro x
  obtain ⟨⟨z,w⟩,rfl⟩ := F.surjective x
  rw [F.symm_apply_apply]
  intro hw
  obtain ⟨_,edge,inside⟩ := example_2_3_7 (euclid n z) w hw
  have len : ‖F (z,w)‖^2 = ‖euclid n z‖^2 + ‖w‖^2 := lengths _
  have on : ‖F (z,w)‖ = 1 ↔ ‖F (z,w)‖^2 = 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (F (z,w))]
  have under : ‖F (z,w)‖ < 1 ↔ ‖F (z,w)‖^2 < 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (F (z,w))]
  rw [mem_sphere,mem_ball,dist_zero_right,on,under,len,edge,inside]
  simp only [U,negativeRegion,mem_setOf_eq,r,graphDefiner,sphereHeight,p069_l57,
    map_smul,sub_eq_zero,sub_neg]
  exact ⟨eq_comm,trivial⟩

abbrev SphereChartLeviIdentity := @p070_l10

end SphereLevi

section Heisenberg
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def p070_l18 (x y : G × ℝ) : G × ℝ :=
  (x.1 + y.1,x.2 + y.2 + 2 * (inner ℂ y.1 x.1).im)
abbrev HeisenbergProduct := @p070_l18

theorem p070_l19 (x y z : G × ℝ) :
    p070_l18 (p070_l18 x y) z = p070_l18 x (p070_l18 y z) ∧
      p070_l18 x 0 = x ∧ p070_l18 0 x = x ∧
      p070_l18 x (-x) = 0 ∧ p070_l18 (-x) x = 0 := by
  refine ⟨Prod.ext (add_assoc _ _ _) ?_,?_,?_,?_,?_⟩
  · simp only [p070_l18,inner_add_left,inner_add_right,add_im]; ring
  all_goals simp [p070_l18,inner_self_eq_norm_sq_to_K,sq,Complex.mul_im]
abbrev HeisenbergGroupLaws := @p070_l19
end Heisenberg

section NormalForm
open Chapter01 Matrix Filter
open scoped ContDiff Topology ComplexConjugate
variable {n : ℕ}

-- Indexing the coordinates by the eigenvalues avoids sorting the
-- positive and negative blocks. The zero eigendirections are retained.
def signedSquares (eigenvalues : Fin n → ℝ) (z : Space n) : ℝ :=
  (∑ i with 0 < eigenvalues i, ‖z i‖^2) - ∑ i with eigenvalues i < 0, ‖z i‖^2

private lemma normalizeLeviMatrix {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    ∃ T : Space n ≃L[ℂ] Space n, ∀ z,
      (star (T z) ⬝ᵥ A *ᵥ T z).re = signedSquares h.eigenvalues z := by
  obtain ⟨B,s,unit,signs,matchSign,_,_,form⟩ := p074_l52 h
  let T := (B.toLinearEquiv' unit.invertible).toContinuousLinearEquiv
  refine ⟨T,fun z => ?_⟩
  change (star (B *ᵥ z) ⬝ᵥ A *ᵥ (B *ᵥ z)).re = _
  rw [form,signedSquares,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,
    dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal,Pi.star_apply,Complex.star_def,mul_left_comm,
    ← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  obtain ⟨neg,zero,pos⟩ := matchSign i
  rcases signs i with eq|eq|eq
  · simp [eq,neg.mp eq,(neg.mp eq).not_gt]
  · simp [eq,zero.mp eq]
  · simp [eq,pos.mp eq,(pos.mp eq).not_gt]

-- The second shear adds i times the pure Hessian. This is twice
-- i times the holomorphic part of the Taylor polynomial as in (2.3).
private lemma removePureTerms {u : Space n → ℝ} (smooth : ContDiffAt ℝ 2 u 0)
    {R : Space n × ℝ → ℝ} (third : p060_l26 3 R 0) :
    ∃ (S G : Space n × ℂ → Space n × ℂ) (E : Space n × ℝ → ℝ),
      Differentiable ℂ S ∧ Differentiable ℂ G ∧ S 0 = 0 ∧
      Function.LeftInverse G S ∧ Function.RightInverse G S ∧ p060_l26 3 E 0 ∧
      ∀ z, let w := S z
        p058_l58 u 0 w.1 w.1 / 2 + R (w.1,w.2.re) - w.2.im =
          signedSquares (complexHessianMatrix_hermitian smooth).eigenvalues z.1 +
            E (z.1,z.2.re) - z.2.im := by
  obtain ⟨T,sign⟩ := normalizeLeviMatrix (complexHessianMatrix_hermitian smooth)
  let P (z) := I * pureForm u 0 z z
  let S (z : Space n × ℂ) := (T z.1,z.2 + P (T z.1))
  let G (z : Space n × ℂ) := (T.symm z.1,z.2 - P z.1)
  let change (z : Space n × ℝ) := (T z.1,z.2 + (P (T z.1)).re)
  have regular : ContDiff ℂ ∞ P := by unfold P; fun_prop
  have realSmooth : ContDiff ℝ ∞ change := by
    have realT : ContDiff ℝ ∞ T := T.contDiff.restrict_scalars ℝ
    have realP := regular.restrict_scalars ℝ
    exact (realT.comp contDiff_fst).prodMk (contDiff_snd.add
      (reCLM.contDiff.comp (realP.comp (realT.comp contDiff_fst))))
  have hol := regular.differentiable (by simp)
  refine ⟨S,G,R ∘ change,?_,?_,?_,?_,?_,vanishingThirdOrder_comp third realSmooth ?_,?_⟩
  · unfold S; fun_prop
  · unfold G; fun_prop
  · simp [S,P,Prod.mk_zero_zero]
  · intro z; simp [S,G]
  · intro z; simp [S,G]
  · simp [change,P,Prod.mk_zero_zero]
  · intro z
    have eq := sign z.1
    rw [complexHessianMatrix_eval smooth] at eq
    dsimp only [S,Function.comp_apply,change]
    rw [splitHessian,eq]
    simp only [P,pureForm_apply,add_re,add_im,I_mul_im]
    ring

-- The first coordinate change is local. The second is globally
-- invertible, and its horizontal part is the signed normalization.
private lemma normalFormAtOrigin {s : Space n × ℂ → ℝ}
    (near : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ s x) (zero : s 0 = 0)
    (slope : ∀ x, fderiv ℝ s 0 x = -x.2.im) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (h : A.IsHermitian)
      (P G : Space n × ℂ → Space n × ℂ) (E : Space n × ℝ → ℝ),
      (∀ z w, star z ⬝ᵥ A *ᵥ w = p066_l90 s 0 (z,0) (w,0)) ∧
      Differentiable ℂ P ∧ P 0 = 0 ∧ (∀ᶠ x in 𝓝 0, G (P x) = x) ∧
      (∀ᶠ y in 𝓝 0, P (G y) = y ∧ DifferentiableAt ℂ G y) ∧ p060_l26 3 E 0 ∧
      ∀ᶠ x in 𝓝 (0 : Space n × ℂ),
        let height := signedSquares h.eigenvalues x.1 + E (x.1,x.2.re)
        (s (P x) = 0 ↔ x.2.im = height) ∧ (s (P x) < 0 ↔ height < x.2.im) := by
  let J := ContinuousLinearMap.inl ℂ (Space n) ℂ
  let u := s ∘ J
  have twice : ContDiffAt ℝ 2 s (J 0) := by
    rw [map_zero]
    exact near.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)
  have smooth : ContDiffAt ℝ 2 u 0 :=
    twice.comp 0 ((J.restrictScalars ℝ).contDiff.contDiffAt)
  have restrict (z) : p058_l58 u 0 z z = p058_l58 s 0 (z,0) (z,0) := by
    rw [show u = s ∘ J by rfl,holomorphicHessianChain J.contDiff.contDiffAt twice]
    have first : fderiv ℂ J = fun _ => J := funext fun _ => J.fderiv
    rw [first,map_zero]
    rw [fderiv_fun_const]
    change fderiv ℝ s 0 0 + p058_l58 s 0 (z,0) (z,0) = _
    rw [map_zero,zero_add]
  obtain ⟨a,L,R,hol,fixed,_,⟨B,left,right⟩,order,graph⟩ := p073_l19 near zero slope
  let F := lastCoordinateChange a L
  obtain ⟨S,T,E,dS,dT,s0,back,forward,third,cancel⟩ := removePureTerms smooth order
  have tend : Tendsto S (𝓝 0) (𝓝 0) := by simpa only [s0] using dS.continuous.tendsto 0
  refine ⟨_,complexHessianMatrix_hermitian smooth,F ∘ S,T ∘ B,E,?_,
    (hol.differentiable (by simp)).comp dS,by simp [F,s0,fixed],?_,?_,third,?_⟩
  · intro z w
    rw [complexHessianMatrix_pair smooth]
    have eq := mixedHessianChain J.contDiff.contDiffAt twice z w
    rw [map_zero,J.fderiv] at eq
    exact eq
  · filter_upwards [tend.eventually left] with x hx
    exact (congrArg T hx).trans (back x)
  · filter_upwards [right] with y hy
    exact ⟨by simp only [Function.comp_apply,forward (B y),F,hy.1],
      (dT _).comp y hy.2⟩
  · filter_upwards [tend.eventually graph] with x hx
    have eq := cancel x
    dsimp only at hx eq ⊢
    rw [restrict] at eq
    rw [Function.comp_apply,show F = lastCoordinateChange a L by rfl,hx.1,hx.2]
    constructor <;> constructor <;> intro side <;> linarith

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  {M : Set X} {p : X} {r : X → ℝ}

-- Scale only the last coordinate of the unitary graph frame. Its
-- horizontal columns are still an orthonormal frame of the complex
-- tangent space, and the new defining equation has derivative −Im dw.
private lemma normalizedFrame (dim : Module.finrank ℂ X = n + 1)
    (level : p054_l20 ∞ M p r) :
    ∃ F : (Space n × ℂ) ≃L[ℂ] X, (∀ z, ‖F (z,0)‖ = ‖euclid n z‖) ∧
      (∀ z, F z ∈ p064_l110 r p ↔ z.2 = 0) ∧
      ∀ z, fderiv ℝ r p (F z) = -z.2.im := by
  obtain ⟨B,φ,k,lengths,negative,slope,_⟩ := hypersurfaceUnitaryGraph dim level
  let a := (-k)⁻¹
  have pos : 0 < a := inv_pos.mpr (neg_pos.mpr negative)
  have nz : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
  let scale : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun w => (a : ℂ) * w
      invFun := fun w => (a : ℂ)⁻¹ * w
      left_inv := fun w => inv_mul_cancel_left₀ nz w
      right_inv := fun w => mul_inv_cancel_left₀ nz w
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun _ _ => mul_left_comm _ _ _
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F := ((ContinuousLinearEquiv.refl ℂ (Space n)).prodCongr scale).trans B
  have linear (z) : fderiv ℝ r p (F z) = -z.2.im := by
    change fderiv ℝ r p (B (z.1,(a : ℂ) * z.2)) = _
    rw [slope]
    simp only [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
    unfold a
    field_simp [negative.ne]
  refine ⟨F,fun z => ?_,fun z => ?_,linear⟩
  · change ‖B (z,scale 0)‖ = _
    rw [map_zero]
    have eq := lengths (z,0)
    simpa using eq
  · change (fderiv ℝ r p (F z) = 0 ∧ fderiv ℝ r p (I • F z) = 0) ↔ _
    rw [← map_smul,linear,linear]
    simp [Complex.ext_iff,and_comm]

-- Lemma 2.3.9. P parametrizes the original neighborhood, so G is
-- the local change of coordinates sending p to the origin. The matrix
-- A is the Levi form of the original equation in the horizontal frame.
theorem lemma_2_3_9 (dim : Module.finrank ℂ X = n + 1) (level : p054_l20 ∞ M p r) :
    ∃ (F : (Space n × ℂ) ≃L[ℂ] X) (A : Matrix (Fin n) (Fin n) ℂ) (h : A.IsHermitian)
      (P : Space n × ℂ → X) (G : X → Space n × ℂ) (E : Space n × ℝ → ℝ),
      (∀ z, ‖F (z,0)‖ = ‖euclid n z‖) ∧ (∀ z, F z ∈ p064_l110 r p ↔ z.2 = 0) ∧
      (∀ z w, star z ⬝ᵥ A *ᵥ w = p066_l90 r p (F (z,0)) (F (w,0))) ∧
      (Finset.univ.filter fun i => 0 < h.eigenvalues i).card +
        (Finset.univ.filter fun i => h.eigenvalues i < 0).card ≤ n ∧
      Differentiable ℂ P ∧ P 0 = p ∧ G p = 0 ∧ (∀ᶠ x in 𝓝 0, G (P x) = x) ∧
      (∀ᶠ y in 𝓝 p, P (G y) = y ∧ DifferentiableAt ℂ G y) ∧ p060_l26 3 E 0 ∧
      (∀ᶠ x in 𝓝 0, P x ∈ M ↔ x.2.im = signedSquares h.eigenvalues x.1 + E (x.1,x.2.re)) ∧
      ∀ U, oriented ∞ U p r → ∀ᶠ x in 𝓝 0,
        P x ∈ U ↔ signedSquares h.eigenvalues x.1 + E (x.1,x.2.re) < x.2.im := by
  obtain ⟨F,lengths,tangent,slope⟩ := normalizedFrame dim level
  let D (z) := p + F z
  let back (x) := F.symm (x-p)
  have dD : ContDiff ℂ ∞ D := contDiff_const.add F.contDiff
  have dBack : Differentiable ℂ back := by unfold back; fun_prop
  have atZero : D 0 = p := by simp [D]
  have atPoint : back p = 0 := by simp [back]
  have derivative : HasFDerivAt D F.toContinuousLinearMap 0 :=
    F.toContinuousLinearMap.hasFDerivAt.const_add p
  have approach : Tendsto D (𝓝 0) (𝓝 p) := atZero ▸ dD.continuous.tendsto 0
  have returnToZero : Tendsto back (𝓝 p) (𝓝 0) := atPoint ▸ dBack.continuous.tendsto p
  let s := r ∘ D
  obtain ⟨regular,_,zero,boundary⟩ := local_data level
  have smooth : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ s z := by
    obtain ⟨_,V,hV,op,d,_⟩ := level
    filter_upwards [approach.eventually (show ∀ᶠ x in 𝓝 p, x ∈ V from hV)] with z hz
    exact (d.contDiffAt (op.mem_nhds hz)).comp z (dD.restrict_scalars ℝ).contDiffAt
  have outer : ContDiffAt ℝ ∞ r (D 0) := by rwa [atZero]
  have linear (z) : fderiv ℝ s 0 z = -z.2.im := by
    have chain := (outer.differentiableAt (by simp)).hasFDerivAt.comp 0
      (derivative.restrictScalars ℝ)
    rw [show s = r ∘ D by rfl,chain.fderiv,ContinuousLinearMap.comp_apply,atZero]
    exact slope z
  obtain ⟨A,h,T,B,E,form,dT,t0,left,right,third,graph⟩ :=
    normalFormAtOrigin smooth (by simp [s,atZero,zero]) linear
  have tend : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [t0] using dT.continuous.tendsto 0
  have toPoint := approach.comp tend
  refine ⟨F,A,h,D ∘ T,B ∘ back,E,lengths,tangent,?_,?_,(dD.differentiable (by simp)).comp dT,
    by simp [t0,atZero],?_,?_,?_,third,?_,?_⟩
  · intro z w
    have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have eq := mixedHessianChain (dD.of_le order).contDiffAt (outer.of_le order) (z,0) (w,0)
    rw [derivative.fderiv,atZero] at eq
    exact (form z w).trans eq
  · rw [← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    · apply Finset.disjoint_left.mpr
      intro i positive negative
      exact (Finset.mem_filter.mp positive).2.not_gt (Finset.mem_filter.mp negative).2
  · rw [Function.comp_apply,atPoint]
    simpa only [t0] using left.self_of_nhds
  · filter_upwards [left] with x hx
    simp [back,D,hx]
  · filter_upwards [returnToZero.eventually right] with y hy
    exact ⟨by simp only [Function.comp_apply,hy.1]; simp [D,back],hy.2.comp y (dBack y)⟩
  · filter_upwards [toPoint.eventually boundary,graph] with x hx eq
    exact hx.trans eq.1
  · intro U side
    filter_upwards [toPoint.eventually side.2,graph] with x hx eq
    exact hx.1.trans eq.2

abbrev LeviNormalForm := @lemma_2_3_9

end NormalForm

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
