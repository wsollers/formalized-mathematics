import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Forms
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Symmetric

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex Set Filter Chapter01
open scoped Topology ComplexConjugate ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {p : E} {r : E → ℝ} {U : Set E}

-- u + ιv, where the formal imaginary unit ι is independent of the
-- ambient complex structure J. Multiplication by ι sends (u,v) to (-v,u).
abbrev p062_l28 (E : Type*) := E × E
abbrev ComplexifiedFibre := p062_l28

-- Group the real and formal imaginary coefficients of each ∂/∂x and ∂/∂y.
-- Only after this regrouping does ordinary complex scaling act on the coefficients.
def fibreCoefficients (n : ℕ) :
    ComplexifiedFibre (Space n) ≃ₗ[ℝ] (Space n × Space n) where
  toFun z := (fun j => ⟨(z.1 j).re,(z.2 j).re⟩, fun j => ⟨(z.1 j).im,(z.2 j).im⟩)
  invFun z := (fun j => ⟨(z.1 j).re,(z.2 j).re⟩, fun j => ⟨(z.1 j).im,(z.2 j).im⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' := by
    intro a z
    apply Prod.ext <;> funext j <;> apply Complex.ext <;> simp [Complex.real_smul]

-- The two coefficient lists in the Wirtinger basis are the evaluations
-- of dz and dz̄ from p. 16 on the given vector.
def wirtingerCoordinates (n : ℕ) : (Space n × Space n) ≃ₗ[ℂ] (Space n × Space n) where
  toFun z := (fun j => (p016_l27 j z).1, fun j => (p016_l27 j z).2)
  invFun w := (fun j => (w.1 j + w.2 j) / 2, fun j => I * (w.2 j - w.1 j) / 2)
  left_inv := by
    intro z
    apply Prod.ext <;> funext j <;>
      simp only [p016_l27,mul_sub,mul_add,← mul_assoc,I_mul_I] <;> ring
  right_inv := by
    intro w
    apply Prod.ext <;> funext j <;>
      simp only [p016_l27,← mul_div_assoc,← mul_assoc,I_mul_I] <;> ring
  map_add' := by
    intro u v
    apply Prod.ext <;> funext j <;> simp [p016_l27] <;> ring
  map_smul' := by
    intro a v
    apply Prod.ext <;> funext j <;> simp [p016_l27,smul_eq_mul] <;> ring

theorem p062_l63 (n : ℕ) :
    (∀ (a : ℂ) (u v : Space n),
      fibreCoefficients n (a.re • u - a.im • v, a.im • u + a.re • v) =
        a • fibreCoefficients n (u,v)) ∧
    Module.finrank ℂ (Space n × Space n) = 2*n ∧
    ∃ basis : Module.Basis (Fin n ⊕ Fin n) ℂ (Space n × Space n), ∀ j : Fin n,
      let x := fun k => p016_l29 k j / 2
      let y := fun k => I * p016_l29 k j / 2
      basis (.inl j) = (x,-y) ∧ basis (.inr j) = (x,y) := by
  let axes := (Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin n))
  refine ⟨?_,?_,axes.map (wirtingerCoordinates n).symm,?_⟩
  · intro a u v
    apply Prod.ext <;> funext j <;> apply Complex.ext <;>
      simp [fibreCoefficients,smul_eq_mul,Complex.real_smul] <;> ring
  · rw [Module.finrank_eq_card_basis axes, Fintype.card_sum, Fintype.card_fin, two_mul]
  intro j
  constructor
  · rw [Module.Basis.map_apply,LinearEquiv.symm_apply_eq]
    apply Prod.ext <;> funext i
    · simpa [axes,wirtingerCoordinates,Pi.single_apply,p016_l29] using
        (congrArg Prod.fst (p016_l33 i j).1).symm
    · simpa [axes,wirtingerCoordinates,Pi.single_apply,p016_l29] using
        (congrArg Prod.snd (p016_l33 i j).1).symm
  · rw [Module.Basis.map_apply,LinearEquiv.symm_apply_eq]
    apply Prod.ext <;> funext i
    · simpa [axes,wirtingerCoordinates,Pi.single_apply,p016_l29] using
        (congrArg Prod.fst (p016_l33 i j).2).symm
    · simpa [axes,wirtingerCoordinates,Pi.single_apply,p016_l29] using
        (congrArg Prod.snd (p016_l33 i j).2).symm
abbrev ComplexifiedTangentBasis := p062_l63

def p063_l03 (anti : Bool) (v : E) : E × E := (v,if anti then I • v else -(I • v))
abbrev TypeVector := @p063_l03

lemma J_sq (v : E) : I • I • v = -v := by rw [smul_smul,I_mul_I,neg_one_smul]

theorem p063_l51 (u v : E) :
    ∃! z : E × E, p063_l03 false z.1 + p063_l03 true z.2 = (u,v) := by
  let a := (2 : ℝ)⁻¹ • (u + I • v)
  let b := (2 : ℝ)⁻¹ • (u - I • v)
  have ha : a + b = u := by
    unfold a b; rw [← smul_add,show u + I • v + (u-I • v) = (2:ℝ) • u by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num)]
  have hb : a - b = I • v := by
    unfold a b; rw [← smul_sub,show u + I • v - (u-I • v) = (2:ℝ) • I • v by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num)]
  refine ⟨(a,b),Prod.ext ha ?_,?_⟩
  · change -(I • a) + I • b = v
    rw [show -(I • a) + I • b = -(I • (a-b)) by rw [smul_sub]; abel,hb,J_sq,neg_neg]
  · rintro ⟨x,y⟩ h
    have h1 : x+y = u := congrArg Prod.fst h
    have h2 : -(I • x) + I • y = v := congrArg Prod.snd h
    have e : x-y = I • v := by rw [← h2,smul_add,smul_neg,J_sq,J_sq,neg_neg,sub_eq_add_neg]
    have t : x+y = a+b := h1.trans ha.symm
    have w : x-y = a-b := e.trans hb.symm
    have xx : x = a := by
      apply smul_right_injective E (show (2 : ℝ) ≠ 0 by norm_num)
      dsimp only
      rw [two_smul,two_smul,show x+x = (x+y)+(x-y) by abel,t,w]; abel
    exact Prod.ext xx (add_left_cancel (xx ▸ t))
abbrev TypeSplitting := @p063_l51

def p063_l60 (f : E → F) (p : E) (v : E × E) :=
  (fderiv ℝ f p v.1,fderiv ℝ f p v.2)
abbrev ComplexifiedDerivative := @p063_l60

theorem proposition_2_3_1 {f : E → F} (d : DifferentiableAt ℂ f p)
    (anti : Bool) (v : E) :
    p063_l60 f p (p063_l03 anti v) = p063_l03 anti (fderiv ℂ f p v) := by
  cases anti <;> simp [p063_l60,p063_l03,d.fderiv_restrictScalars ℝ]
abbrev DifferentialPreservesTypes := @proposition_2_3_1

theorem exercise_2_3_1 {f : E → F} {g : F → E} (d : DifferentiableAt ℂ f p)
    (e : DifferentiableAt ℂ g (f p)) (l : g ∘ f =ᶠ[𝓝 p] id)
    (h : f ∘ g =ᶠ[𝓝 (f p)] id) (anti : Bool) :
    Set.BijOn (p063_l60 f p) (range (p063_l03 (E := E) anti))
      (range (p063_l03 (E := F) anti)) := by
  have ep : g (f p) = p := l.self_of_nhds
  have left (v : E) : fderiv ℂ g (f p) (fderiv ℂ f p v) = v := by
    rw [← ContinuousLinearMap.comp_apply,← fderiv_comp p e d,l.fderiv_eq]
    simp
  have right (v : F) : fderiv ℂ f p (fderiv ℂ g (f p) v) = v := by
    have df : DifferentiableAt ℂ f (g (f p)) := by rwa [ep]
    have q := fderiv_comp (f p) df e
    rw [ep,h.fderiv_eq] at q
    rw [← ContinuousLinearMap.comp_apply,← q]; simp
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩; exact ⟨_,(proposition_2_3_1 d _ _).symm⟩
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ he
    rw [proposition_2_3_1 d,proposition_2_3_1 d] at he
    have eq := congrArg (fun z : F × F => fderiv ℂ g (f p) z.1) he
    simpa [p063_l03,left] using congrArg (p063_l03 anti) eq
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,⟨fderiv ℂ g (f p) w,rfl⟩,by rw [proposition_2_3_1 d,right]⟩
abbrev InverseOnTypes := @exercise_2_3_1

theorem exercise_2_3_2 {f : E → F} (d : DifferentiableAt ℝ f p)
    (h : MapsTo (p063_l60 f p) (range (p063_l03 (E := E) false))
      (range (p063_l03 (E := F) false))) : DifferentiableAt ℂ f p := by
  let A := fderiv ℝ f p
  have e (v : E) : A (I • v) = I • A v := by
    obtain ⟨w,hw⟩ := h (mem_range_self (f := p063_l03 false) v)
    have hw' : w = A v := congrArg Prod.fst hw
    simpa [p063_l03,p063_l60,hw',A] using (congrArg Prod.snd hw).symm
  let L : E →L[ℂ] F :=
    { toFun := A
      map_add' := map_add A
      map_smul' := by
        intro z v
        change A (z • v) = z • A v
        conv_lhs => rw [← re_add_im z,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
        rw [map_add,map_smul,map_smul,e,← Complex.coe_smul,← Complex.coe_smul,
          ← mul_smul,← add_smul,re_add_im]
      cont := A.continuous }
  exact (show HasFDerivAt f L p from hasFDerivAt_of_restrictScalars ℝ d.hasFDerivAt rfl).differentiableAt
abbrev TypeCriterion := @exercise_2_3_2

theorem p063_l57 {f : E → ℂ} (d : DifferentiableAt ℝ f p) :
    DifferentiableAt ℂ f p ↔
      ∀ v, fderiv ℝ f p v + I * fderiv ℝ f p (I • v) = 0 := by
  constructor
  · intro h v
    rw [h.fderiv_restrictScalars ℝ]
    simp [← mul_assoc]
  · intro h
    apply exercise_2_3_2 d
    rintro _ ⟨v,rfl⟩
    have e := congrArg (fun z => I * z) (h v)
    simp only [mul_add,← mul_assoc,I_mul_I,neg_one_mul,mul_zero] at e
    exact ⟨fderiv ℝ f p v,Prod.ext rfl (by
      simp [p063_l03,p063_l60,sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e :
        I * fderiv ℝ f p v - fderiv ℝ f p (I • v) = 0)])⟩
abbrev AntiholomorphicAnnihilator := @p063_l57

abbrev p064_l37 := @Chapter01.p030_l63
abbrev HolomorphicBlock := @p064_l37

def p064_l50 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (anti : Bool) :=
  Set.univ (α := E) ×ˢ range (p063_l03 (E := E) anti)
abbrev AmbientTypeBundle := @p064_l50

def p064_l55 (anti : Bool) (U : Set E) (X : E → E × E × E) :=
  ContDiffOn ℝ ∞ X U ∧ ∀ p ∈ U, (X p).1 = p ∧ X p ∈ p064_l50 E anti
abbrev SmoothTypeField := @p064_l55

def p064_l56 (r : E → ℝ) (p : E) : Set (E × E) :=
  {z | fderiv ℝ r p z.1 = 0 ∧ fderiv ℝ r p z.2 = 0}
abbrev ComplexifiedTangent := @p064_l56

def p064_l110 (r : E → ℝ) (p : E) : Set E :=
  {v | fderiv ℝ r p v = 0 ∧ fderiv ℝ r p (I • v) = 0}
abbrev ComplexTangent := @p064_l110

section HypersurfaceSplitting

variable {n : ℕ}

-- Apply dr to both parts of a formal tangent vector. Grouping the real
-- coordinate coefficients as on p. 62 makes this a complex linear form.
def complexDefiningDifferential (r : Space n → ℝ) (p : Space n) :
    (Space n × Space n) →ₗ[ℂ] ℂ where
  toFun z := ⟨fderiv ℝ r p ((fibreCoefficients n).symm z).1,
    fderiv ℝ r p ((fibreCoefficients n).symm z).2⟩
  map_add' := by
    intro z w
    apply Complex.ext <;> simp
  map_smul' := by
    intro a z
    obtain ⟨⟨u,v⟩,rfl⟩ := (fibreCoefficients n).surjective z
    rw [← (p062_l63 n).1 a u v]
    apply Complex.ext <;> simp [smul_eq_mul]
    ring

lemma complexDefiningDifferential_apply (r : Space n → ℝ) (p : Space n)
    (z : Space n × Space n) :
    complexDefiningDifferential r p (fibreCoefficients n z) =
      ⟨fderiv ℝ r p z.1, fderiv ℝ r p z.2⟩ := by
  simp [complexDefiningDifferential]

def ambientTypeSpace (n : ℕ) (anti : Bool) : Submodule ℂ (Space n × Space n) where
  carrier := range (fun v : Space n => fibreCoefficients n (p063_l03 anti v))
  zero_mem' := ⟨0, by cases anti <;> simp [p063_l03,Prod.mk_zero_zero]⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    refine ⟨v+w,?_⟩
    rw [← map_add]
    apply congrArg (fibreCoefficients n)
    apply Prod.ext
    · rfl
    · cases anti <;> simp [p063_l03,smul_add]
      abel
  smul_mem' := by
    rintro a _ ⟨v,rfl⟩
    refine ⟨a.re • v - a.im • (p063_l03 anti v).2,?_⟩
    unfold p063_l03
    rw [← (p062_l63 n).1]
    apply congrArg (fibreCoefficients n)
    apply Prod.ext
    · rfl
    · cases anti <;>
        simp [smul_add,smul_sub,smul_comm I a.re,smul_comm I a.im,J_sq]
      abel

lemma ambientTypes_disjoint (n : ℕ) :
    Disjoint (ambientTypeSpace n false) (ambientTypeSpace n true) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,equal⟩
  have same := (fibreCoefficients n).injective equal
  have directions : y = x := congrArg Prod.fst same
  subst y
  have opposite : I • x = -(I • x) := congrArg Prod.snd same
  have vanishes : I • x = 0 := by
    apply smul_right_injective (Space n) (show (2 : ℝ) ≠ 0 by norm_num)
    dsimp only
    rw [two_smul,smul_zero]
    exact eq_neg_iff_add_eq_zero.mp opposite
  have zero : x = 0 := by simpa [J_sq] using congrArg (fun v => I • v) vanishes
  simp [zero,p063_l03,Prod.mk_zero_zero]

lemma ambientTypes_span (z : Space n × Space n) :
    ∃ x ∈ ambientTypeSpace n false, ∃ y ∈ ambientTypeSpace n true, x + y = z := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (fibreCoefficients n).surjective z
  obtain ⟨⟨x,y⟩,sum,_⟩ := p063_l51 u v
  refine ⟨fibreCoefficients n (p063_l03 false x),⟨x,rfl⟩,
    fibreCoefficients n (p063_l03 true y),⟨y,rfl⟩,?_⟩
  rw [← map_add]
  exact congrArg (fibreCoefficients n) sum

-- When dr takes value one on a vector of each type, subtracting
-- the corresponding multiples leaves two tangent components.
private lemma splitKernelByTypes {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] ℂ) (P Q : Submodule ℂ V)
    (separate : Disjoint P Q) (split : ∀ z, ∃ x ∈ P, ∃ y ∈ Q, x + y = z)
    {a b : V} (ha : a ∈ P) (hb : b ∈ Q) (da : D a = 1) (db : D b = 1) :
    let H := P ⊓ LinearMap.ker D
    let A := Q ⊓ LinearMap.ker D
    let B := Submodule.span ℂ {a-b}
    Disjoint H A ∧ Disjoint (H ⊔ A) B ∧ LinearMap.ker D = (H ⊔ A) ⊔ B ∧
      Module.finrank ℂ B = 1 := by
  dsimp only
  have nonzero : a - b ≠ 0 := by
    intro zero
    have inBoth : a ∈ Q := (sub_eq_zero.mp zero).symm ▸ hb
    have vanishes := Submodule.disjoint_def.mp separate a ha inBoth
    rw [vanishes,map_zero] at da
    exact zero_ne_one da
  refine ⟨separate.mono inf_le_left inf_le_left,?_,?_,finrank_span_singleton nonzero⟩
  · apply Submodule.disjoint_def.mpr
    intro z inSum inLine
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp inLine
    obtain ⟨x,hx,y,hy,equal⟩ := Submodule.mem_sup.mp inSum
    have both : x - c • a = -(c • b) - y := by
      rw [smul_sub] at equal
      calc
        _ = x + y - c • a - y := by abel
        _ = _ := by rw [equal]; abel
    have inQ : x - c • a ∈ Q := by
      rw [both]
      exact Q.sub_mem (Q.neg_mem (Q.smul_mem c hb)) hy.1
    have projected := Submodule.disjoint_def.mp separate _ (P.sub_mem hx.1 (P.smul_mem c ha)) inQ
    have tangent : D x = 0 := hx.2
    have coefficient : c = 0 := by
      simpa [tangent,da] using congrArg D projected
    rw [coefficient,zero_smul]
  · apply le_antisymm
    · intro z tangent
      obtain ⟨x,hx,y,hy,rfl⟩ := split z
      have cancel : D y + D x = 0 := by
        rw [add_comm,← map_add]
        exact tangent
      refine Submodule.mem_sup.mpr ⟨(x - D x • a) + (y + D x • b),?_,D x • (a-b),
        Submodule.mem_span_singleton.mpr ⟨D x,rfl⟩,?_⟩
      · refine Submodule.mem_sup.mpr ⟨x - D x • a,⟨P.sub_mem hx (P.smul_mem _ ha),?_⟩,
          y + D x • b,⟨Q.add_mem hy (Q.smul_mem _ hb),?_⟩,rfl⟩
        · simp [LinearMap.mem_ker,da]
        · simpa [LinearMap.mem_ker,db] using cancel
      · rw [smul_sub]
        abel
    · refine sup_le (sup_le inf_le_right inf_le_right) ?_
      rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,map_sub,da,db,sub_self]

private lemma transverseWithTangentRotation {M : Set E} (regular : p054_l20 ∞ M p r) :
    ∃ N, fderiv ℝ r p N = 1 ∧ fderiv ℝ r p (I • N) = 0 := by
  let D := fderiv ℝ r p
  have nonzero : D.toLinearMap ≠ 0 := fun e => (local_data regular).2.1
    (ContinuousLinearMap.ext fun y => DFunLike.congr_fun e y)
  obtain ⟨x,hx⟩ := LinearMap.surjective nonzero 1
  change D x = 1 at hx
  -- Adjust x in its complex line to kill dr on the rotated vector.
  let b := D (I • x)
  let N := (1+b^2)⁻¹ • (x + b • I • x)
  change ∃ N, D N = 1 ∧ D (I • N) = 0
  refine ⟨N,?_,?_⟩
  · simp only [N,map_smul,map_add,hx,smul_eq_mul]
    change (1+b^2)⁻¹ * (1 + b*b) = 1
    rw [← sq,inv_mul_cancel₀ (by positivity)]
  · unfold N
    rw [smul_comm I (1+b^2)⁻¹,smul_add,smul_comm I b,J_sq]
    simp [hx,b]

-- Supplied proof of the decomposition on p. 64. The difference of the
-- two lifts of N is (0, -2 JN) in formal coordinates, so the leftover
-- line is the complexification of the real tangent direction JN.
theorem p064_l103 {M : Set (Space n)} {p : Space n} {r : Space n → ℝ}
    (regular : p054_l20 ∞ M p r) :
    let T := LinearMap.ker (complexDefiningDifferential r p)
    let H := ambientTypeSpace n false ⊓ T
    let A := ambientTypeSpace n true ⊓ T
    (∀ z, fibreCoefficients n z ∈ T ↔ z ∈ p064_l56 r p) ∧
    (∀ anti v, fibreCoefficients n (p063_l03 anti v) ∈ T ↔ v ∈ p064_l110 r p) ∧
    Module.finrank ℂ T = 2*n - 1 ∧
    ∃ N, fderiv ℝ r p N = 1 ∧ fderiv ℝ r p (I • N) = 0 ∧
      let B := Submodule.span ℂ {fibreCoefficients n (p063_l03 false N) -
        fibreCoefficients n (p063_l03 true N)}
      Disjoint H A ∧ Disjoint (H ⊔ A) B ∧ T = (H ⊔ A) ⊔ B ∧ Module.finrank ℂ B = 1 := by
  obtain ⟨N,transverse,rotated⟩ := transverseWithTangentRotation regular
  let D := complexDefiningDifferential r p
  let lift := fun anti => fibreCoefficients n (p063_l03 anti N)
  have normalized (anti : Bool) : D (lift anti) = 1 := by
    unfold D lift
    rw [complexDefiningDifferential_apply]
    cases anti <;> apply Complex.ext <;> simp [p063_l03,transverse,rotated]
  have nonzero : D ≠ 0 := by
    intro zero
    have value := normalized false
    rw [zero,LinearMap.zero_apply] at value
    exact zero_ne_one value
  refine ⟨?_,?_,?_,N,transverse,rotated,?_⟩
  · intro z
    rw [LinearMap.mem_ker,complexDefiningDifferential_apply,Complex.ext_iff]
    simp [p064_l56]
  · intro anti v
    rw [LinearMap.mem_ker,complexDefiningDifferential_apply,Complex.ext_iff]
    cases anti <;> simp [p063_l03,p064_l110]
  · have dimension := Module.Dual.finrank_ker_add_one_of_ne_zero (f := D) nonzero
    rw [(p062_l63 n).2.1] at dimension
    change Module.finrank ℂ (LinearMap.ker D) = 2*n - 1
    omega
  · exact splitKernelByTypes D _ _ (ambientTypes_disjoint n) ambientTypes_span
      (a := lift false) (b := lift true) ⟨N,rfl⟩ ⟨N,rfl⟩ (normalized false) (normalized true)
abbrev HypersurfaceTypeSplitting := @p064_l103

end HypersurfaceSplitting

theorem p064_l137 (r : E → ℝ) (p : E) :
    p064_l110 r p = (fun v => I • v) '' (definition_2_2_3 r p : Set E) ∩
      (definition_2_2_3 r p : Set E) ∧ MapsTo (fun v => I • v) (p064_l110 r p) (p064_l110 r p) := by
  constructor
  · ext v
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨-(I • v),by change fderiv ℝ r p _ = 0; simp [b],by simp [J_sq]⟩,a⟩
    · rintro ⟨⟨w,hw,rfl⟩,e⟩
      change fderiv ℝ r p w = 0 at hw
      exact ⟨e,by simp [J_sq,hw]⟩
  · rintro v ⟨a,b⟩
    exact ⟨b,by simp [J_sq,a]⟩
abbrev MaximalComplexDirection := @p064_l137

theorem exercise_2_3_3 (r : E → ℝ) (p : E) (z : E × E) (anti : Bool) :
    ((I • z.1,I • z.2) = (if anti then (z.2,-z.1) else (-z.2,z.1)) ∧
      z ∈ p064_l56 r p) ↔ ∃ v ∈ p064_l110 r p, z = p063_l03 anti v := by
  constructor
  · rintro ⟨e,h,h'⟩
    have eq := congrArg Prod.fst e
    refine ⟨z.1,⟨h,?_⟩,Prod.ext rfl ?_⟩ <;>
      cases anti <;> simp [p063_l03] at eq ⊢ <;> simp [eq,h']
  · rintro ⟨v,⟨h,h'⟩,rfl⟩
    cases anti <;> simp [p063_l03,p064_l56,h,h',J_sq]
abbrev StructureEigenspaces := @exercise_2_3_3

theorem proposition_2_3_2_inclusion [CompleteSpace E] {M : Set E} {N : Set F}
    {f : E → F} {s : F → ℝ} (h : p054_l20 ∞ M p r) (k : p054_l20 ∞ N (f p) s)
    (d : DifferentiableAt ℂ f p) (m : MapsTo f M N) :
    MapsTo (fderiv ℂ f p) (p064_l110 r p) (p064_l110 s (f p)) := by
  have t := proposition_2_2_6_inclusion h k (d.restrictScalars ℝ) m
  rw [d.fderiv_restrictScalars ℝ] at t
  intro v hv
  refine ⟨t hv.1,?_⟩
  rw [← map_smul]; exact t hv.2
abbrev MapsComplexTangents := @proposition_2_3_2_inclusion

-- Hermitian extension of the real Hessian: conjugate the row, not the column.
def p067_l08 (r : E → ℝ) (p : E) (u v : E × E) : ℂ :=
  let H := p058_l58 r p
  ↑(H u.1 v.1 + H u.2 v.2) + I * ↑(H u.1 v.2 - H u.2 v.1)
abbrev HermitianizedHessian := @p067_l08

def p066_l90 (r : E → ℝ) (p v w : E) :=
  p067_l08 r p (p063_l03 false v) (p063_l03 false w) / 4
abbrev ComplexHessian := @p066_l90

def p066_l71 (r : E → ℝ) (p : E) (v : p064_l110 r p) := (p066_l90 r p v v).re
abbrev LeviForm := @p066_l71

theorem exercise_2_3_4 (h : ContDiffAt ℝ 2 r p) :
    (∀ x y, conj (p067_l08 r p x y) = p067_l08 r p y x) ∧
    (∀ x y, conj (p066_l90 r p x y) = p066_l90 r p y x) := by
  have s : ∀ a b, p058_l58 r p a b = p058_l58 r p b a := h.isSymmSndFDerivAt (by simp)
  have e (x y : E × E) : conj (p067_l08 r p x y) = p067_l08 r p y x := by
    dsimp only [p067_l08]
    rw [s x.1 y.1,s x.2 y.2,s x.1 y.2,s x.2 y.1]
    simp; ring
  exact ⟨e,by intro x y; simp [p066_l90,e,show (4:ℂ) = 1+1+1+1 by norm_num]⟩
abbrev HessianHermitian := @exercise_2_3_4

theorem exercise_2_3_6 (r : E → ℝ) (p x y : E) (s t : Bool) :
    p067_l08 r p (p063_l03 s x) (p063_l03 t y) / 4 =
      p067_l08 r p ((2 : ℝ)⁻¹ • p063_l03 s x) ((2 : ℝ)⁻¹ • p063_l03 t y) := by
  simp [p067_l08,smul_eq_mul]; ring
abbrev HessianChangeOfBasis := @exercise_2_3_6

theorem p068_l03 (r : E → ℝ) (p v : E) :
    (p066_l90 r p v v).re =
      (p058_l58 r p v v + p058_l58 r p (I • v) (I • v)) / 4 := by
  simp [p066_l90,p067_l08,p063_l03,Complex.div_re] <;> ring
abbrev DirectionalQuarterTrace := @p068_l03

theorem exercise_2_3_5 (a b : ℝ) :
    (0 < a → 0 < b → 0 < (a+b)/4) ∧ (a < 0 → b < 0 → (a+b)/4 < 0) ∧
    ∀ c : ℝ, ∃ x y : ℝ, 0 < x ∧ y < 0 ∧ (x+y)/4 = c := by
  refine ⟨by intros; linarith,by intros; linarith,fun c =>
    ⟨4*(|c|+1),4*(c-|c|-1),by positivity,by linarith [le_abs_self c],by ring⟩⟩
abbrev QuarterTraceSigns := exercise_2_3_5

lemma J_ne {v : E} (hv : v ≠ 0) : I • v ≠ 0 :=
  fun e => hv (neg_eq_zero.mp (by rw [← J_sq v,e,smul_zero]))

lemma mean_test {a b : ℝ} {s : Bool} (ha : test s a) (hb : test s b) :
    test s ((a+b)/4) := by cases s <;> simp [test] at * <;> linarith

theorem exercise_2_3_7 (s : Bool) (h : ∀ v ≠ 0, test s (p058_l58 r p v v)) :
    ∀ v ≠ 0, test s (p066_l90 r p v v).re := by
  intro v hv
  rw [p068_l03]
  exact mean_test (h v hv) (h _ (J_ne hv))
abbrev RealToComplexPositivity := @exercise_2_3_7

def leviTest (s : Bool) (r : E → ℝ) (p : E) :=
  ∀ v : p064_l110 r p, v.val ≠ 0 → test s (p066_l71 r p v)

def definition_2_3_5 (s : Bool) (U : Set E) (p : E) :=
  p054_l25 U ∧ ∃ r, oriented ∞ U p r ∧ leviTest s r p
abbrev LeviPseudoconvexAt := @definition_2_3_5

def p066_l67 (U : Set E) (p : E) :=
  definition_2_3_5 false U p ∧ ¬ definition_2_3_5 true U p
abbrev WeakLeviPoint := @p066_l67

def p066_l69 (s : Bool) (U : Set E) :=
  Chapter00.p006_l08 U ∧ p054_l25 U ∧ (s = true → Bornology.IsBounded U) ∧
    ∀ p ∈ frontier U, definition_2_3_5 s U p
abbrev LeviDomain := @p066_l69

theorem exercise_2_3_9 {s : Bool} (h : p058_l55 s U) : p066_l69 s U := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun p hp => ?_⟩
  obtain ⟨sm,r,hr,q⟩ := h.2.2.2 p hp
  refine ⟨sm,r,hr,fun v hv => ?_⟩
  rw [p066_l71,p068_l03]
  exact mean_test (q _ v.property.1 hv) (q _ v.property.2 (J_ne hv))
abbrev ConvexImpliesLevi := @exercise_2_3_9

theorem exercise_2_3_10 [FiniteDimensional ℝ E] (h : definition_2_3_5 true U p) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier U → definition_2_3_5 true U x := by
  obtain ⟨sm,r,⟨⟨_,V,hV,o,d,t⟩,sg⟩,hc⟩ := h
  have dc : ContDiffAt ℝ 1 (fderiv ℝ r) p := (d.contDiffAt hV).fderiv_right (WithTop.coe_le_coe.mpr le_top)
  let Q (x v : E) := p058_l58 r x v v + p058_l58 r x (I • v) (I • v)
  have near : ∀ᶠ x in 𝓝 p, ∀ v ∈ Metric.sphere (0 : E) 1,
      v ∈ p064_l110 r x → 0 < Q x v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have c : ContinuousAt (fun z : E × E => fderiv ℝ r z.1) (p,v) :=
      dc.continuousAt.comp continuousAt_fst
    have j : ContinuousAt (fun z : E × E => I • z.2) (p,v) := by fun_prop
    by_cases av : fderiv ℝ r p v = 0
    · by_cases bv : fderiv ℝ r p (I • v) = 0
      · have a : 0 < (p066_l90 r p v v).re :=
          hc ⟨v,av,bv⟩ (by intro e; change v = 0 at e; simp [e,Metric.mem_sphere] at hv)
        rw [p068_l03] at a
        have b : 0 < Q p v := by unfold Q; linarith
        have cd : ContinuousAt (fun z : E × E => p058_l58 r z.1) (p,v) :=
          (dc.continuousAt_fderiv (by simp)).comp continuousAt_fst
        have cq : ContinuousAt (fun z : E × E => Q z.1 z.2) (p,v) :=
          ((cd.clm_apply continuousAt_snd).clm_apply continuousAt_snd).add
            ((cd.clm_apply j).clm_apply j)
        exact (cq.eventually (lt_mem_nhds b)).mono fun _ h _ => h
      · exact ((c.clm_apply j).eventually_ne bv).mono fun _ h m => (h m.2).elim
    · exact ((c.clm_apply continuousAt_snd).eventually_ne av).mono fun _ h m => (h m.1).elim
  filter_upwards [near,hV,eventually_eventually_nhds.mpr sg] with x hx xv xs
  intro xf
  refine ⟨sm,r,⟨⟨xf,V,o.mem_nhds xv,o,d,t⟩,xs⟩,?_⟩
  rintro ⟨v,av,bv⟩ ne
  change v ≠ 0 at ne
  have hn := norm_pos_iff.mpr ne
  have m : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [Metric.mem_sphere,norm_smul,abs_of_pos hn,hn.ne']
  have a := hx _ m ⟨by simp [av],by rw [smul_comm I]; simp [bv]⟩
  change 0 < (p066_l90 r x v v).re
  rw [p068_l03]
  apply div_pos _ (by norm_num)
  have eq : Q x (‖v‖⁻¹ • v) = (‖v‖⁻¹)^2 * Q x v := by
    unfold Q
    rw [smul_comm I]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
  rw [eq] at a
  exact pos_of_mul_pos_right a (sq_nonneg _)
abbrev StrongLeviOpen := @exercise_2_3_10

theorem p067_l03 {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] :
    p066_l69 true (Metric.ball (0 : G) 1) ∧
    ∀ p v : G, (p066_l90 radial p v v).re = ‖v‖^2 := by
  letI : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  refine ⟨exercise_2_3_9 (example_2_2_8 G),fun p v => ?_⟩
  simp only [p068_l03,radial_hess,real_inner_self_eq_norm_sq,norm_smul,norm_I,one_mul]
  ring
abbrev BallLeviIdentity := @p067_l03

def p077_l33 (U : Set E) (p : E) :=
  ∃ W ∈ 𝓝 p, IsOpen W ∧ ∃ f : E → ℂ, DifferentiableOn ℂ f W ∧
    f p = 1 ∧ ∀ z ∈ ((W ∩ closure U) ∩ {p}ᶜ), ‖f z‖ < 1
abbrev LocalPeak := @p077_l33

def p077_l44 (M : Set E) :=
  ∀ p ∈ M, ∃ r, p054_l20 ∞ M p r ∧ ∀ v : p064_l110 r p, p066_l71 r p v = 0
abbrev LeviFlat := @p077_l44

theorem p077_l45 (r : E → ℝ) (p : E) :
    (∀ v : p064_l110 r p, p066_l71 r p v = 0) ↔
    leviTest false r p ∧ leviTest false (fun x => -r x) p := by
  have m (v) : v ∈ p064_l110 (fun x => -r x) p ↔ v ∈ p064_l110 r p := by
    simp [p064_l110,fderiv_fun_neg]
  have e (v) : (p066_l90 (fun x => -r x) p v v).re = -(p066_l90 r p v v).re := by
    have eq : fderiv ℝ (fun x => -r x) = -fderiv ℝ r := funext fun _ => fderiv_fun_neg
    simp only [p068_l03,p058_l58,eq,fderiv_neg,ContinuousLinearMap.neg_apply]; ring
  constructor
  · intro h
    refine ⟨fun v _ => (h v).ge,fun v _ => ?_⟩
    change 0 ≤ (p066_l90 (fun x => -r x) p v v).re
    rw [e]; exact neg_nonneg.mpr (h ⟨_,(m _).mp v.property⟩).le
  · rintro ⟨a,b⟩ v
    by_cases hv : v.val = 0
    · simp [p066_l71,p068_l03,hv]
    have ne : 0 ≤ (p066_l90 (fun x => -r x) p v v).re := b ⟨_,(m _).mpr v.property⟩ hv
    rw [e] at ne
    exact le_antisymm (neg_nonneg.mp ne) (a v hv)
abbrev TwoSidedLevi := @p077_l45

-- In Exercise 2.3.20 we count the free coordinates by n, so the
-- ambient space has complex dimension n+1, including the case n = 0.
theorem exercise_2_3_20 {V : Set ℂ} (smooth : p054_l25 V) (n : ℕ) :
    let U := V ×ˢ (univ : Set (Space n))
    p054_l25 U ∧ p077_l44 (frontier U) := by
  let U := V ×ˢ (univ : Set (Space n))
  let projection := ContinuousLinearMap.fst ℝ ℂ (Space n)
  have lift (p : ℂ × Space n) (hp : p ∈ frontier U) :
      ∃ s, oriented ∞ U p s ∧ ∀ v : p064_l110 s p, p066_l71 s p v = 0 := by
    have base : p.1 ∈ frontier V := by simpa [U] using hp
    obtain ⟨r,regular,sides⟩ := smooth.2 p.1 base
    obtain ⟨_,W,near,opened,diff,level⟩ := regular
    let s := r ∘ projection
    have derivative (q : ℂ × Space n) (hq : q.1 ∈ W) :
        fderiv ℝ s q = (fderiv ℝ r q.1).comp projection :=
      (((diff.contDiffAt (opened.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
        q projection.hasFDerivAt).fderiv
    have plane : oriented ∞ U p s := by
      refine ⟨⟨hp,projection ⁻¹' W,projection.continuous.continuousAt.preimage_mem_nhds near,
        opened.preimage projection.continuous,
        diff.comp projection.contDiff.contDiffOn (fun _ hx => hx),?_⟩,?_⟩
      · intro q hq
        refine ⟨?_,?_⟩
        · rw [derivative q hq]
          intro vanishes
          apply (level q.1 hq).1
          ext1 w
          exact DFunLike.congr_fun vanishes (w,0)
        · simpa [U,s,projection] using (level q.1 hq).2
      · filter_upwards [projection.continuous.continuousAt.eventually sides] with q signs
        simpa [U,s,projection,closure_prod_eq] using signs
    refine ⟨s,plane,?_⟩
    rintro ⟨v,tangent,rotated⟩
    have first : fderiv ℝ s p = (fderiv ℝ r p.1).comp projection :=
      derivative p (mem_of_mem_nhds near)
    rw [first] at tangent rotated
    change fderiv ℝ r p.1 v.1 = 0 at tangent
    change fderiv ℝ r p.1 (I • v.1) = 0 at rotated
    -- A nonzero planar component together with its rotation would
    -- span the plane and force dr to vanish.
    have vertical : v.1 = 0 := by
      by_contra nonzero
      apply (level p.1 (mem_of_mem_nhds near)).1
      ext1 w
      have expand : w = (w/v.1).re • v.1 + (w/v.1).im • (I • v.1) := by
        rw [← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,re_add_im,
          smul_eq_mul,div_mul_cancel₀ _ nonzero]
      conv_lhs => rw [expand]
      rw [map_add,map_smul,map_smul,tangent,rotated]
      simp
    have nearby : fderiv ℝ s =ᶠ[𝓝 p] fun q => (fderiv ℝ r q.1).comp projection := by
      filter_upwards [projection.continuous.continuousAt.preimage_mem_nhds near] with q hq
      exact derivative q hq
    have twice : ContDiffAt ℝ 1 (fderiv ℝ r) p.1 :=
      (diff.contDiffAt near).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have along := twice.differentiableAt_one.hasFDerivAt.comp p projection.hasFDerivAt
    have hessian (w : ℂ × Space n) : p058_l58 s p w w = p058_l58 r p.1 w.1 w.1 := by
      unfold p058_l58
      erw [nearby.fderiv_eq,(along.clm_comp (hasFDerivAt_const projection p)).fderiv]
      simp [projection]
    simp [p066_l71,p068_l03,hessian,vertical]
  exact ⟨⟨smooth.1.prod isOpen_univ,fun p hp =>
    let ⟨s,plane,_⟩ := lift p hp
    ⟨s,plane⟩⟩,fun p hp =>
    let ⟨s,plane,flat⟩ := lift p hp
    ⟨s,plane.1,flat⟩⟩
abbrev PlanarProductLeviFlat := @exercise_2_3_20

theorem exercise_2_3_21 (L : E →L[ℝ] ℝ) (h : L ≠ 0) (a : ℝ) :
    p077_l44 {x | L x = a} := by
  let r (x) := L x - a
  have d : fderiv ℝ r = fun _ => L := by ext1 x; simp [r,fderiv_sub_const]
  intro p hp
  refine ⟨r,⟨hp,univ,univ_mem,isOpen_univ,by unfold r; fun_prop,fun x _ =>
    ⟨by rwa [d],sub_eq_zero.symm⟩⟩,fun v => ?_⟩
  simp [p066_l71,p068_l03,p058_l58,d]
abbrev RealHyperplaneFlat := @exercise_2_3_21

private lemma imaginaryDifferential {f : E → ℂ} (holomorphic : DifferentiableAt ℂ f p)
    (v : E) : fderiv ℝ (fun z => (f z).im) p v = (fderiv ℂ f p v).im := by
  change fderiv ℝ (imCLM ∘ f) p v = _
  rw [fderiv_comp _ imCLM.differentiableAt (holomorphic.restrictScalars ℝ),
    imCLM.fderiv,holomorphic.fderiv_restrictScalars ℝ]
  rfl

-- Differentiate the imaginary part a second time in a fixed direction.
-- Rotating both slots multiplies the complex second derivative by i².
private lemma imaginaryLeviZero {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}
    (opened : IsOpen U) (holomorphic : definition_1_1_2 U f)
    {q : Space n} (hq : q ∈ U) (v : Space n) :
    (p066_l90 (fun z => (f z).im) q v v).re = 0 := by
  let r := fun z => (f z).im
  have regular := (complex_smooth opened holomorphic).contDiffAt (opened.mem_nhds hq)
  have realSmooth : ContDiffAt ℝ ∞ r q :=
    imCLM.contDiff.contDiffAt.comp q (regular.restrict_scalars ℝ)
  have complexDiff : ContDiffAt ℂ 1 (fderiv ℂ f) q :=
    regular.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have realDiff : ContDiffAt ℝ 1 (fderiv ℝ r) q :=
    realSmooth.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have hessian (w : Space n) :
      p058_l58 r q w w = (fderiv ℂ (fderiv ℂ f) q w w).im := by
    have first : (fun z => fderiv ℝ r z w) =ᶠ[𝓝 q] fun z => (fderiv ℂ f z w).im := by
      filter_upwards [opened.mem_nhds hq] with z hz
      exact imaginaryDifferential ((joint opened holomorphic).differentiableAt
        (opened.mem_nhds hz)) w
    have evaluate : DifferentiableAt ℂ (fun z => fderiv ℂ f z w) q :=
      complexDiff.differentiableAt_one.clm_apply (differentiableAt_const w)
    have second := DFunLike.congr_fun (first.fderiv_eq (𝕜 := ℝ)) w
    rw [imaginaryDifferential evaluate,
      fderiv_clm_apply realDiff.differentiableAt_one (differentiableAt_const w),
      fderiv_clm_apply complexDiff.differentiableAt_one (differentiableAt_const w)] at second
    simpa [p058_l58] using second
  change (p066_l90 r q v v).re = 0
  rw [p068_l03,hessian,hessian]
  simp [smul_eq_mul,← mul_assoc]

theorem exercise_2_3_22 {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}
    (opened : IsOpen U) (holomorphic : definition_1_1_2 U f)
    {p : Space n} (point : p ∈ {z ∈ U | (f z).im = 0}) (regular : fderiv ℂ f p ≠ 0) :
    ∃ W ∈ 𝓝 p, IsOpen W ∧ W ⊆ U ∧ p ∈ {z ∈ W | (f z).im = 0} ∧
      p077_l44 {z ∈ W | (f z).im = 0} := by
  let r := fun z => (f z).im
  have near := opened.mem_nhds point.1
  have smooth : ContDiffOn ℝ ∞ r U :=
    imCLM.contDiff.comp_contDiffOn (proposition_1_1_3 opened holomorphic).1
  have nonzero : fderiv ℝ r p ≠ 0 := by
    intro vanishes
    have imaginary (v : Space n) : (fderiv ℂ f p v).im = 0 := by
      rw [← imaginaryDifferential ((joint opened holomorphic).differentiableAt near)]
      exact DFunLike.congr_fun vanishes v
    apply regular
    ext1 v
    apply Complex.ext
    · simpa [smul_eq_mul] using imaginary (I • v)
    · exact imaginary v
  have continuous := (smooth.contDiffAt near).continuousAt_fderiv (by simp)
  obtain ⟨W,inside,openW,contains⟩ := mem_nhds_iff.mp
    (inter_mem near (continuous.eventually_ne nonzero))
  have subset : W ⊆ U := fun _ hz => (inside hz).1
  refine ⟨W,openW.mem_nhds contains,openW,subset,⟨contains,point.2⟩,?_⟩
  intro q member
  refine ⟨r,⟨member,W,openW.mem_nhds member.1,openW,smooth.mono subset,?_⟩,?_⟩
  · intro z hz
    exact ⟨(inside hz).2,fun h => h.2,fun h => ⟨hz,h⟩⟩
  · intro v
    exact imaginaryLeviZero opened holomorphic (subset member.1) v.val
abbrev RegularImaginaryLevelLeviFlat := @exercise_2_3_22

theorem exercise_2_3_24_counterexample :
    let D := Metric.ball (0 : ℂ) 1
    Chapter00.p006_l08 D ∧ p054_l25 D ∧ p077_l44 (frontier D) ∧ Bornology.IsBounded D := by
  have d := example_2_2_8 ℂ
  refine ⟨d.1,d.2.1,?_,Metric.isBounded_ball⟩
  intro p hp
  have h := (p055_l11 p hp).1
  refine ⟨radial,h,?_⟩
  rintro ⟨v,a,b⟩
  have e : v = 0 := by
    by_contra ne
    apply (local_data h).2.1
    ext1 w
    have eq : w = (w/v).re • v + (w/v).im • (I • v) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,re_add_im,
        smul_eq_mul,div_mul_cancel₀ _ ne]
    conv_lhs => rw [eq]
    rw [map_add,map_smul,map_smul,a,b]; simp
  subst v
  simp [p066_l71,p068_l03]
abbrev FlatCircleBoundary := exercise_2_3_24_counterexample

section QuadraticCoefficients

open Matrix

variable {n : ℕ}
local notation "Coefficients" => Matrix (Fin n) (Fin n) ℂ

-- The order of the factors in (2.2) puts the conjugated variable
-- first in the mixed block.
def quadraticExpansion (A B C : Coefficients) (z : Space n) :=
  z ⬝ᵥ A *ᵥ z + star z ⬝ᵥ B *ᵥ star z + star z ⬝ᵥ C *ᵥ z

private def symmetricPart (A : Coefficients) := (2 : ℂ)⁻¹ • (A + Aᵀ)

private lemma symmetricPart_isSymm (A : Coefficients) : (symmetricPart A).IsSymm := by
  rw [Matrix.IsSymm,symmetricPart,transpose_smul,transpose_add,transpose_transpose,add_comm]

private lemma symmetricPart_value (A : Coefficients) (z : Space n) :
    z ⬝ᵥ symmetricPart A *ᵥ z = z ⬝ᵥ A *ᵥ z := by
  rw [symmetricPart,smul_mulVec,dotProduct_smul,add_mulVec,dotProduct_add,
    dotProduct_transpose_mulVec,smul_eq_mul]
  ring

private lemma symmetricCoefficients {A B : Coefficients} (left : A.IsSymm) (right : B.IsSymm)
    (same : ∀ z, z ⬝ᵥ A *ᵥ z = z ⬝ᵥ B *ᵥ z) : A = B := by
  have swap {M : Coefficients} (symm : M.IsSymm) (x y : Space n) :
      y ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ y := by
    rw [← dotProduct_transpose_mulVec,symm.eq]
  have pair (x y : Space n) : x ⬝ᵥ A *ᵥ y = x ⬝ᵥ B *ᵥ y := by
    have h := same (x + y)
    simp only [mulVec_add,add_dotProduct,dotProduct_add,swap left x y,swap right x y] at h
    linear_combination (h - same x - same y) / 2
  ext i j
  simpa using pair (Pi.single i 1) (Pi.single j 1)

private lemma mixedCoefficients {A B : Coefficients}
    (same : ∀ z, star z ⬝ᵥ A *ᵥ z = star z ⬝ᵥ B *ᵥ z) : A = B := by
  have pair (x y : Space n) : star x ⬝ᵥ A *ᵥ y = star x ⬝ᵥ B *ᵥ y := by
    have plus := same (x + y)
    have rotate := same (x + I • y)
    simp only [star_add,mulVec_add,add_dotProduct,dotProduct_add] at plus
    simp only [star_add,star_smul,star_def,conj_I,mulVec_add,mulVec_smul,add_dotProduct,
      dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul] at rotate
    ring_nf at rotate
    simp only [I_sq] at rotate
    apply mul_left_cancel₀ I_ne_zero
    linear_combination (I * (plus - same x - same y) + rotate - same x - same y) / 2
  ext i j
  simpa using pair (Pi.single i 1) (Pi.single j 1)

private lemma scaledExpansion (A B C : Coefficients) (z : Space n) (a : ℂ) :
    quadraticExpansion A B C (a • z) =
      a ^ 2 * (z ⬝ᵥ A *ᵥ z) + (conj a) ^ 2 * (star z ⬝ᵥ B *ᵥ star z) +
      (conj a * a) * (star z ⬝ᵥ C *ᵥ z) := by
  simp only [quadraticExpansion,star_smul,star_def,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  ring

-- Evaluating at z, iz and (1+i)z separates the pure and mixed
-- quadratic values. Polarization then recovers every entry.
private lemma expansionUnique {A B C P Q R : Coefficients} (a : A.IsSymm) (b : B.IsSymm)
    (p : P.IsSymm) (q : Q.IsSymm)
    (same : quadraticExpansion A B C = quadraticExpansion P Q R) :
    A = P ∧ B = Q ∧ C = R := by
  have values (z : Space n) :
      z ⬝ᵥ A *ᵥ z = z ⬝ᵥ P *ᵥ z ∧ star z ⬝ᵥ B *ᵥ star z = star z ⬝ᵥ Q *ᵥ star z ∧
      star z ⬝ᵥ C *ᵥ z = star z ⬝ᵥ R *ᵥ z := by
    have original := congrFun same z
    unfold quadraticExpansion at original
    have rotated := congrFun same (I • z)
    rw [scaledExpansion,scaledExpansion,conj_I,I_sq,neg_sq,I_sq,neg_mul I I,I_mul_I] at rotated
    have diagonal := congrFun same ((1 + I) • z)
    have square : (1 + I) ^ 2 = 2 * I := by rw [add_sq,I_sq]; ring
    have opposite : (1 + -I) ^ 2 = -(2 * I) := by rw [add_sq,neg_sq,I_sq]; ring
    have product : (1 + -I) * (1 + I) = 2 := by
      rw [add_mul,neg_mul,mul_add,mul_add,I_mul_I]
      ring
    rw [scaledExpansion,scaledExpansion,map_add,map_one,conj_I,square,opposite,product] at diagonal
    have mixed : star z ⬝ᵥ C *ᵥ z = star z ⬝ᵥ R *ᵥ z := by
      linear_combination (original + rotated) / 2
    refine ⟨?_,?_,mixed⟩
    · apply mul_left_cancel₀ I_ne_zero
      linear_combination (2 * I * (original - mixed) + diagonal - 2 * mixed) / 4
    · apply mul_left_cancel₀ I_ne_zero
      linear_combination (2 * I * (original - mixed) - diagonal + 2 * mixed) / 4
  exact ⟨symmetricCoefficients a p (fun z => (values z).1),
    symmetricCoefficients b q (fun z => by simpa using (values (star z)).2.1),
    mixedCoefficients (fun z => (values z).2.2)⟩

private lemma conjugatePairing (A : Coefficients) (x y : Space n) :
    star (x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ Aᴴ *ᵥ star x := by
  rw [← star_dotProduct_star,star_mulVec,← dotProduct_mulVec]

private lemma conjugateExpansion (A B C : Coefficients) (z : Space n) :
    star (quadraticExpansion A B C z) = quadraticExpansion Bᴴ Aᴴ Cᴴ z := by
  simp only [quadraticExpansion,star_add,conjugatePairing,star_star]
  rw [add_comm (star z ⬝ᵥ Aᴴ *ᵥ star z)]

theorem exercise_2_3_14 (A B C : Coefficients) :
    ∃ P Q : Coefficients, P.IsSymm ∧ Q.IsSymm ∧
      quadraticExpansion A B C = quadraticExpansion P Q C ∧
      (∀ X Y Z : Coefficients, X.IsSymm → Y.IsSymm →
        quadraticExpansion A B C = quadraticExpansion X Y Z → P = X ∧ Q = Y ∧ C = Z) ∧
      ((∀ z, (quadraticExpansion A B C z).im = 0) →
        (∀ k l, Q k l = conj (P k l)) ∧ C.IsHermitian) := by
  let P := symmetricPart A
  let Q := symmetricPart B
  have p : P.IsSymm := symmetricPart_isSymm A
  have q : Q.IsSymm := symmetricPart_isSymm B
  have equivalent : quadraticExpansion A B C = quadraticExpansion P Q C := by
    funext z
    simp only [P,Q,quadraticExpansion,symmetricPart_value]
  refine ⟨P,Q,p,q,equivalent,fun _ _ _ x y equal =>
    expansionUnique p q x y (equivalent.symm.trans equal),?_⟩
  intro real
  rw [equivalent] at real
  have fixed : quadraticExpansion P Q C = quadraticExpansion Qᴴ Pᴴ Cᴴ := by
    funext z
    rw [← conjugateExpansion,star_def]
    exact (Complex.conj_eq_iff_im.mpr (real z)).symm
  obtain ⟨_,conjugate,hermitian⟩ := expansionUnique p q q.conjTranspose p.conjTranspose fixed
  refine ⟨fun k l => ?_,hermitian.symm⟩
  rw [conjugate,conjTranspose_apply,p.apply k l,star_def]
abbrev UniqueRealQuadraticExpansion := @exercise_2_3_14

-- A smooth substitution fixing the origin preserves the vanishing
-- of the constant, linear and quadratic terms. Both terms in the
-- second derivative chain rule contain a vanishing derivative of R.
lemma vanishingThirdOrder_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : X → ℝ} {T : X → X} (remainder : p060_l26 3 R 0)
    (smooth : ContDiff ℝ ∞ T) (fixes : T 0 = 0) : p060_l26 3 (R ∘ T) 0 := by
  have value : R 0 = 0 := by
    simpa [iteratedFDeriv_zero_apply] using
      congrArg (fun L => L (0 : Fin 0 → X)) (remainder.2 0 (by decide))
  have linear : fderiv ℝ R 0 = 0 := by
    ext x
    simpa [iteratedFDeriv_one_apply] using
      congrArg (fun L => L ![x]) (remainder.2 1 (by decide))
  have quadratic : fderiv ℝ (fderiv ℝ R) 0 = 0 := by
    ext x y
    simpa [iteratedFDeriv_two_apply] using
      congrArg (fun L => L ![x,y]) (remainder.2 2 (by decide))
  have outer : ContDiffAt ℝ ∞ R (T 0) := by rw [fixes]; exact remainder.1
  have once : ContDiffAt ℝ 1 R (T 0) := outer.of_le (WithTop.coe_le_coe.mpr le_top)
  have first : fderiv ℝ (R ∘ T) =ᶠ[𝓝 0] fun x => (fderiv ℝ R (T x)).comp (fderiv ℝ T x) := by
    filter_upwards [smooth.continuous.continuousAt.eventually (once.eventually (by simp))]
      with x hx
    exact (hx.differentiableAt_one.hasFDerivAt.comp x
      (smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  have dR : ContDiffAt ℝ 1 (fderiv ℝ R) (T 0) :=
    outer.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have dT : ContDiff ℝ 1 (fderiv ℝ T) := smooth.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have along := dR.differentiableAt_one.hasFDerivAt.comp 0
    (smooth.differentiable (by simp) 0).hasFDerivAt
  have d : fderiv ℝ (R ∘ T) 0 = 0 := by simp [first.self_of_nhds,fixes,linear]
  have dd : fderiv ℝ (fderiv ℝ (R ∘ T)) 0 = 0 := by
    erw [first.fderiv_eq,(along.clm_comp (dT.differentiable (by simp) 0).hasFDerivAt).fderiv]
    simp [fixes,linear,quadratic]
  refine ⟨outer.comp 0 smooth.contDiffAt,?_⟩
  intro j hj
  ext m
  interval_cases j
  · simp [iteratedFDeriv_zero_apply,fixes,value]
  · simp [iteratedFDeriv_one_apply,d]
  · simp [iteratedFDeriv_two_apply,dd]

def quadraticShift (A : Coefficients) (z : Space n) := 2 * I * (z ⬝ᵥ A *ᵥ z)

def quadraticShear (A : Coefficients) (p : Space n × ℂ) :=
  (p.1,p.2 + quadraticShift A p.1)

private lemma quadraticShiftSmooth (A : Coefficients) :
    ContDiff ℂ ∞ (quadraticShift A) := by
  unfold quadraticShift Matrix.mulVec dotProduct
  fun_prop

-- The imaginary part of the shift equals the sum of the two
-- pure quadratic terms. Symmetrization leaves each value unchanged.
private lemma shiftCancellation {A B C : Coefficients}
    (real : ∀ z, (quadraticExpansion A B C z).im = 0) :
    C.IsHermitian ∧ ∀ z : Space n, quadraticExpansion A B C z = ↑(quadraticShift A z).im + star z ⬝ᵥ C *ᵥ z := by
  have equivalent : quadraticExpansion A B C =
      quadraticExpansion (symmetricPart A) (symmetricPart B) C := by
    funext w
    simp only [quadraticExpansion,symmetricPart_value]
  have fixed : quadraticExpansion (symmetricPart A) (symmetricPart B) C =
      quadraticExpansion (symmetricPart B)ᴴ (symmetricPart A)ᴴ Cᴴ := by
    funext w
    rw [← conjugateExpansion,← equivalent,star_def]
    exact (Complex.conj_eq_iff_im.mpr (real w)).symm
  obtain ⟨_,conjugate,hermitian⟩ := expansionUnique (symmetricPart_isSymm A) (symmetricPart_isSymm B)
    (symmetricPart_isSymm B).conjTranspose (symmetricPart_isSymm A).conjTranspose fixed
  refine ⟨hermitian.symm,?_⟩
  intro z
  rw [equivalent,quadraticExpansion,conjugate,← conjugatePairing,symmetricPart_value,
    quadraticShift,star_def]
  congr 1
  apply Complex.ext <;> simp
  ring

def inverseQuadraticShear (A : Coefficients) (p : Space n × ℂ) :=
  (p.1,p.2 - quadraticShift A p.1)

theorem p074_l20 {A B C : Coefficients}
    (real : ∀ z, (quadraticExpansion A B C z).im = 0)
    {R : Space n × ℝ → ℝ} (remainder : p060_l26 3 R 0) :
    Differentiable ℂ (quadraticShear A) ∧ Differentiable ℂ (inverseQuadraticShear A) ∧
    Function.LeftInverse (inverseQuadraticShear A) (quadraticShear A) ∧
    Function.RightInverse (inverseQuadraticShear A) (quadraticShear A) ∧
    quadraticShear A 0 = 0 ∧ C.IsHermitian ∧
    ∃ E : Space n × ℝ → ℝ, p060_l26 3 E 0 ∧ ∀ z : Space n, ∀ w : ℂ,
      let w' := (quadraticShear A (z,w)).2
      (quadraticExpansion A B C z).re + R (z,w'.re) - w'.im =
        (star z ⬝ᵥ C *ᵥ z).re + E (z,w.re) - w.im := by
  have shift := quadraticShiftSmooth A
  have differentiable := shift.differentiable (by simp)
  have forward : Differentiable ℂ (quadraticShear A) :=
    differentiable_fst.prodMk (differentiable_snd.add (differentiable.comp differentiable_fst))
  have backward : Differentiable ℂ (inverseQuadraticShear A) :=
    differentiable_fst.prodMk (differentiable_snd.sub (differentiable.comp differentiable_fst))
  have zero : quadraticShift A 0 = 0 := by simp [quadraticShift]
  let T (p : Space n × ℝ) := (p.1,p.2 + (quadraticShift A p.1).re)
  have smooth : ContDiff ℝ ∞ T := contDiff_fst.prodMk
    (contDiff_snd.add (reCLM.contDiff.comp ((shift.restrict_scalars ℝ).comp contDiff_fst)))
  obtain ⟨hermitian,cancel⟩ := shiftCancellation real
  refine ⟨forward,backward,fun p => ?_,fun p => ?_,?_,hermitian,
    R ∘ T,vanishingThirdOrder_comp remainder smooth (by simp [T,zero]),?_⟩
  · simp [quadraticShear,inverseQuadraticShear]
  · simp [quadraticShear,inverseQuadraticShear]
  · simp [quadraticShear,zero]
  intro z w
  simp only [quadraticShear,cancel z,add_re,add_im,ofReal_re,Function.comp_apply,T]
  ring
abbrev HolomorphicQuadraticShear := @p074_l20

end QuadraticCoefficients

section HermitianNormalization

open Matrix
variable {n : ℕ}
local notation "Coefficients" => Matrix (Fin n) (Fin n) ℂ

-- Keep the null directions. Every other eigenvector gets a positive scale
-- whose square divides its eigenvalue by its absolute value.
private def eigenScale (x : ℝ) := if x = 0 then 1 else (Real.sqrt |x|)⁻¹

private lemma eigenScale_ne_zero (x : ℝ) : eigenScale x ≠ 0 := by
  unfold eigenScale
  split
  · exact one_ne_zero
  · exact inv_ne_zero (Real.sqrt_pos.2 (abs_pos.mpr ‹x ≠ 0›)).ne'

private lemma scaledSign (x : ℝ) : eigenScale x * x * eigenScale x = Real.sign x := by
  by_cases zero : x = 0
  · simp [zero]
  have root := (Real.sqrt_pos.2 (abs_pos.mpr zero)).ne'
  rw [eigenScale, if_neg zero]
  field_simp
  rw [Real.sq_sqrt (abs_nonneg x)]
  rcases lt_or_gt_of_ne zero with neg | pos
  · simp [Real.sign_of_neg neg, abs_of_neg neg]
  · simp [Real.sign_of_pos pos, abs_of_pos pos]

-- Label the diagonal entries with the same indices as the eigenvalues,
-- so repeated eigenvalues are counted with their multiplicities.
theorem p074_l52 {A : Coefficients} (h : A.IsHermitian) :
    ∃ (T : Coefficients) (s : Fin n → ℝ), IsUnit T ∧
      (∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) ∧
      (∀ i, (s i = -1 ↔ h.eigenvalues i < 0) ∧ (s i = 0 ↔ h.eigenvalues i = 0) ∧
        (s i = 1 ↔ 0 < h.eigenvalues i)) ∧
      Tᴴ * A * T = diagonal (fun i => (s i : ℂ)) ∧
      Tᴴ * (-A) * T = diagonal (fun i => -(s i : ℂ)) ∧
      ∀ z : Space n, star (T *ᵥ z) ⬝ᵥ A *ᵥ (T *ᵥ z) =
        star z ⬝ᵥ (diagonal (fun i => (s i : ℂ))) *ᵥ z := by
  let U : Coefficients := h.eigenvectorUnitary
  let D : Coefficients := diagonal (fun i => (eigenScale (h.eigenvalues i) : ℂ))
  let s := fun i => Real.sign (h.eigenvalues i)
  have eigenbasis : Uᴴ * A * U = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    exact e
  have invertibleU : IsUnit U := Unitary.isUnit_coe
  have invertibleD : IsUnit D := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (eigenScale_ne_zero _)
  have normalized : (U * D)ᴴ * A * (U * D) = diagonal (fun i => (s i : ℂ)) := by
    have self : Dᴴ = D := by simp [D]
    rw [conjTranspose_mul, self, ← Matrix.mul_assoc, Matrix.mul_assoc D,
      Matrix.mul_assoc D, eigenbasis]
    unfold D
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, scaledSign, s]
  refine ⟨U * D,s,invertibleU.mul invertibleD,fun i => Real.sign_apply_eq _,?_,
    normalized,?_,?_⟩
  · intro i
    rcases lt_trichotomy (h.eigenvalues i) 0 with neg | zero | pos
    · norm_num [s,Real.sign_of_neg neg,neg,neg.ne,neg.not_gt]
    · simp [s,zero]
    · norm_num [s,Real.sign_of_pos pos,pos,pos.ne',pos.not_gt]
  · rw [Matrix.mul_neg, Matrix.neg_mul, normalized, ← diagonal_neg]
  · intro z
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, normalized]

abbrev SignedHermitianCongruence := @p074_l52

end HermitianNormalization

section HessianInertia

open Matrix
variable {n : ℕ}
local notation "FullMatrix" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ

-- Use the real axes v₁,…,vₙ and their rotations by i. The standard
-- coordinate vectors give the x and y derivatives on ℂⁿ.
private def realBlock (r : E → ℝ) (p : E) (v w : Fin n → E) :=
  Matrix.of fun i j => (p058_l58 r p (v i) (w j) : ℂ)

def fullRealHessian (r : E → ℝ) (p : E) (v : Fin n → E) : FullMatrix :=
  let w := fun i => I • v i
  fromBlocks (realBlock r p v v) (realBlock r p v w) (realBlock r p w v) (realBlock r p w w)

private def complexBlock (r : E → ℝ) (p : E) (v : Fin n → E) (s t : Bool) :=
  Matrix.of fun i j => p067_l08 r p ((2 : ℝ)⁻¹ • p063_l03 s (v i))
    ((2 : ℝ)⁻¹ • p063_l03 t (v j))

def fullComplexHessian (r : E → ℝ) (p : E) (v : Fin n → E) : FullMatrix :=
  fromBlocks (complexBlock r p v false false) (complexBlock r p v false true)
    (complexBlock r p v true false) (complexBlock r p v true true)

private def wirtingerMatrix (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
  fromBlocks ((2 : ℂ)⁻¹ • 1) ((2 : ℂ)⁻¹ • 1) ((-I / 2) • 1) ((I / 2) • 1)

private lemma wirtingerCongruence (r : E → ℝ) (p : E) (v : Fin n → E) :
    (wirtingerMatrix n)ᴴ * fullRealHessian r p v * wirtingerMatrix n =
      fullComplexHessian r p v := by
  simp only [wirtingerMatrix, fullRealHessian, fullComplexHessian, fromBlocks_conjTranspose,
    conjTranspose_smul, conjTranspose_one, fromBlocks_multiply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  all_goals
    ext i j
    simp only [complexBlock, realBlock, Matrix.of_apply, ← exercise_2_3_6]
    simp [p067_l08, p063_l03, smul_eq_mul]
    ring_nf
    rw [I_sq]
    ring

private lemma wirtingerOrthogonality :
    wirtingerMatrix n * (wirtingerMatrix n)ᴴ = (2 : ℂ)⁻¹ • (1 : FullMatrix) := by
  conv_rhs => rw [← fromBlocks_one, fromBlocks_smul]
  simp only [wirtingerMatrix, fromBlocks_conjTranspose, conjTranspose_smul,
    conjTranspose_one, fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_one]
  congr 1
  all_goals
    ext i j
    by_cases h : i = j <;> simp [h, smul_eq_mul]
  all_goals ring_nf
  rw [I_sq]
  ring

-- The three multiplicities are the counts of 1, -1 and 0 in this multiset.
def hessianInertia {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :=
  H.charpoly.roots.map fun z => Real.sign z.re

private lemma diagonalInertia {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    hessianInertia (diagonal d) = Finset.univ.val.map (fun i => Real.sign (d i).re) := by
  rw [hessianInertia, charpoly_diagonal, Polynomial.roots_prod]
  · simp [Multiset.map_map]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma halfInertia {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (h : H.IsHermitian) : hessianInertia ((2 : ℂ)⁻¹ • H) = hessianInertia H := by
  have diagonalize (d : ι → ℂ) :
      hessianInertia ((h.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal d *
        star (h.eigenvectorUnitary : Matrix ι ι ℂ)) = hessianInertia (diagonal d) := by
    unfold hessianInertia
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, diagonalize, diagonalize,
    diagonalInertia, diagonalInertia]
  congr 1
  funext i
  change Real.sign (((2 : ℂ)⁻¹ * (h.eigenvalues i : ℂ))).re = Real.sign (h.eigenvalues i : ℂ).re
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ofReal_re]
  rcases lt_trichotomy (h.eigenvalues i) 0 with neg | zero | pos
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg (by norm_num) neg), Real.sign_of_neg neg]
  · simp [zero]
  · rw [Real.sign_of_pos (mul_pos (by norm_num) pos), Real.sign_of_pos pos]

-- Here Sylvester's law can be seen directly: cycling T past the other
-- factors in the characteristic polynomial leaves half the real Hessian.
theorem p067_l111 (v : Fin n → E) (h : ContDiffAt ℝ 2 r p) :
    (fullRealHessian r p v).IsHermitian ∧ (fullComplexHessian r p v).IsHermitian ∧
      hessianInertia (fullComplexHessian r p v) = hessianInertia (fullRealHessian r p v) := by
  have symm : ∀ x y, p058_l58 r p x y = p058_l58 r p y x := h.isSymmSndFDerivAt (by simp)
  have realHermitian : (fullRealHessian r p v).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    cases i <;> cases j <;> simp [fullRealHessian, realBlock, symm]
  rw [← wirtingerCongruence]
  refine ⟨realHermitian,isHermitian_conjTranspose_mul_mul _ realHermitian,?_⟩
  refine Eq.trans ?_ (halfInertia realHermitian)
  unfold hessianInertia
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, wirtingerOrthogonality,
    Matrix.smul_mul, Matrix.one_mul]

abbrev FullHessianInertia := @p067_l111

end HessianInertia

section VariableRank

variable {n : ℕ}

/-- Complexify both real tangent directions, also when the codimension
exceeds one. The coefficients are grouped as in the basis on p. 62. -/
def complexifiedPlane (V : Submodule ℝ (Space n)) : Submodule ℂ (Space n × Space n) where
  carrier := {z | ((fibreCoefficients n).symm z).1 ∈ V ∧
    ((fibreCoefficients n).symm z).2 ∈ V}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw
    simp only [mem_setOf_eq,map_add,Prod.fst_add,Prod.snd_add]
    exact ⟨V.add_mem hz.1 hw.1,V.add_mem hz.2 hw.2⟩
  smul_mem' := by
    intro t z hz
    obtain ⟨⟨u,v⟩,rfl⟩ := (fibreCoefficients n).surjective z
    simp only [mem_setOf_eq,← (p062_l63 n).1,LinearEquiv.symm_apply_apply] at hz ⊢
    exact ⟨V.sub_mem (V.smul_mem _ hz.1) (V.smul_mem _ hz.2),
      V.add_mem (V.smul_mem _ hz.1) (V.smul_mem _ hz.2)⟩

def tangentTypePlane (V : Submodule ℝ (Space n)) (anti : Bool) :=
  ambientTypeSpace n anti ⊓ complexifiedPlane V

private lemma typeMembership (V : Submodule ℝ (Space n)) (anti : Bool) (v : Space n) :
    fibreCoefficients n (p063_l03 anti v) ∈ tangentTypePlane V anti ↔
      v ∈ V ∧ I • v ∈ V := by
  have ambient : fibreCoefficients n (p063_l03 anti v) ∈ ambientTypeSpace n anti := ⟨v,rfl⟩
  rw [tangentTypePlane,Submodule.mem_inf,and_iff_right ambient]
  cases anti <;> simp [complexifiedPlane,p063_l03]

private lemma conjugateType (V : Submodule ℝ (Space n)) {z : Space n × Space n}
    {anti : Bool} (hz : z ∈ tangentTypePlane V anti) :
    star z ∈ tangentTypePlane V (!anti) := by
  obtain ⟨v,rfl⟩ := hz.1
  have eq : star (fibreCoefficients n (p063_l03 anti v)) =
      fibreCoefficients n (p063_l03 (!anti) v) := by
    cases anti <;> apply Prod.ext <;> funext i <;> apply Complex.ext <;>
      simp [fibreCoefficients,p063_l03]
  rw [eq,typeMembership]
  exact (typeMembership V anti v).mp hz

-- Conjugation is real linear and involutive. Taking real dimensions
-- counts each complex dimension twice on both sides.
lemma tangentTypeRanks (V : Submodule ℝ (Space n)) :
    Module.finrank ℂ (tangentTypePlane V false) = Module.finrank ℂ (tangentTypePlane V true) := by
  let exchange : tangentTypePlane V false ≃ₗ[ℝ] tangentTypePlane V true :=
    { toFun := fun z => ⟨star z.val,conjugateType V (anti := false) (z := z.val) z.property⟩
      invFun := fun z => ⟨star z.val,conjugateType V (anti := true) (z := z.val) z.property⟩
      left_inv := fun _ => Subtype.ext (star_star _)
      right_inv := fun _ => Subtype.ext (star_star _)
      map_add' := fun _ _ => Subtype.ext (star_add _ _)
      map_smul' := fun a z => Subtype.ext (by
        change star (a • z.val) = a • star z.val
        simp) }
  have same := exchange.finrank_eq
  have twice (anti : Bool) : Module.finrank ℝ (tangentTypePlane V anti) =
      2 * Module.finrank ℂ (tangentTypePlane V anti) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  rw [twice,twice] at same
  omega

-- A smooth graph in ℂ² with equation w = (Re z)². Its complex-valued
-- defining equation is a submersion in the real sense everywhere.
def rankJumpEquation (z : Space 2) : ℂ := z 1 - ((z 0).re : ℂ)^2

def rankJumpPlane (z : Space 2) :=
  LinearMap.ker (fderiv ℝ rankJumpEquation z).toLinearMap

private lemma rankJumpDerivative (z v : Space 2) :
    fderiv ℝ rankJumpEquation z v = v 1 - 2 * ((z 0).re : ℂ) * (v 0).re := by
  let coord (i : Fin 2) := (ContinuousLinearMap.proj i : Space 2 →L[ℝ] ℂ)
  let horizontal := ofRealCLM.comp (reCLM.comp (coord 0))
  have d := ((coord 1).hasFDerivAt (x := z)).sub
    ((horizontal.hasFDerivAt (x := z)).mul horizontal.hasFDerivAt)
  have eq : rankJumpEquation = fun x => coord 1 x - horizontal x * horizontal x := by
    funext x; unfold rankJumpEquation; rw [sq]; rfl
  rw [eq]
  erw [d.fderiv]
  simp [coord,horizontal]
  ring

theorem remark_2_3_4 :
    (∀ m (V : Submodule ℝ (Space m)), Module.finrank ℂ (tangentTypePlane V false) =
      Module.finrank ℂ (tangentTypePlane V true)) ∧
    ContDiff ℝ ∞ rankJumpEquation ∧
    (∀ z, Function.Surjective (fderiv ℝ rankJumpEquation z) ∧
      Module.finrank ℝ (rankJumpPlane z) = 2) ∧
    rankJumpEquation 0 = 0 ∧ rankJumpEquation ![1,1] = 0 ∧
    0 < Module.finrank ℂ (tangentTypePlane (rankJumpPlane 0) false) ∧
    Module.finrank ℂ (tangentTypePlane (rankJumpPlane ![1,1]) false) = 0 := by
  refine ⟨fun _ V => tangentTypeRanks V,?_,?_,?_,?_,?_,?_⟩
  · unfold rankJumpEquation
    let coord (i : Fin 2) := (ContinuousLinearMap.proj i : Space 2 →L[ℝ] ℂ)
    let horizontal := ofRealCLM.comp (reCLM.comp (coord 0))
    exact (coord 1).contDiff.sub (horizontal.contDiff.pow 2)
  · intro z
    have onto : Function.Surjective (fderiv ℝ rankJumpEquation z).toLinearMap := by
      intro w
      refine ⟨![0,w],?_⟩
      change fderiv ℝ rankJumpEquation z ![0,w] = w
      simp [rankJumpDerivative]
    refine ⟨onto,?_⟩
    have ranks := (fderiv ℝ rankJumpEquation z).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Complex.finrank_real_complex] at ranks
    have dim : Module.finrank ℝ (Space 2) = 4 := by
      simp [Space,p013_l04,Module.finrank_pi_fintype,Complex.finrank_real_complex]
    unfold rankJumpPlane
    rw [dim] at ranks
    omega
  · simp [rankJumpEquation]
  · simp [rankJumpEquation]
  · let v : Space 2 := ![1,0]
    have tangent : fibreCoefficients 2 (p063_l03 false v) ∈
        tangentTypePlane (rankJumpPlane 0) false := by
      rw [typeMembership]
      simp [rankJumpPlane,rankJumpDerivative,v]
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨_,tangent⟩,?_⟩
    intro zero
    have vanishes : p063_l03 false v = 0 := (fibreCoefficients 2).map_eq_zero_iff.mp
      (congrArg Subtype.val zero)
    simpa [p063_l03,v] using congrArg (fun z => z.1 0) vanishes
  · have trivialPlane : tangentTypePlane (rankJumpPlane ![1,1]) false = ⊥ := by
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨v,rfl⟩ := hz.1
      have tangent := (typeMembership _ _ _).mp hz
      have first : fderiv ℝ rankJumpEquation ![1,1] v = 0 := tangent.1
      have second : fderiv ℝ rankJumpEquation ![1,1] (I • v) = 0 := tangent.2
      simp [rankJumpDerivative,Complex.ext_iff] at first second
      have zero : v = 0 := by
        funext j
        fin_cases j <;> apply Complex.ext <;> simp <;> linarith
      simp [zero,p063_l03,Prod.mk_zero_zero]
    rw [trivialPlane,finrank_bot]
abbrev VariableComplexTangency := remark_2_3_4

end VariableRank

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
