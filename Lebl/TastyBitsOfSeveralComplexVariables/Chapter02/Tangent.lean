import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Domains
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter Function Module
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {M U : Set E} {p v : E} {r s : E → ℝ}

def p054_l20 (k : WithTop ℕ∞) (M : Set E) (p : E) (r : E → ℝ) :=
  p ∈ M ∧ ∃ V ∈ 𝓝 p, IsOpen V ∧ ContDiffOn ℝ k r V ∧
    ∀ q ∈ V, fderiv ℝ r q ≠ 0 ∧ (q ∈ M ↔ r q = 0)
abbrev DefiningFunction := @p054_l20

def definition_2_2_1 (k : WithTop ℕ∞) (M : Set E) :=
  ∀ p ∈ M, ∃ r, p054_l20 k M p r
abbrev Hypersurface := @definition_2_2_1

def oriented (k : WithTop ℕ∞) (U : Set E) (p : E) (r : E → ℝ) :=
  p054_l20 k (frontier U) p r ∧
  ∀ᶠ q in 𝓝 p, (q ∈ U ↔ r q < 0) ∧ (q ∉ closure U ↔ 0 < r q)

def p054_l21 (k : WithTop ℕ∞) (U : Set E) :=
  IsOpen U ∧ ∀ p ∈ frontier U, ∃ r, oriented k U p r
abbrev BoundaryClass := @p054_l21

abbrev p054_l25 (U : Set E) := p054_l21 ∞ U
abbrev SmoothBoundary := @p054_l25

def definition_2_2_2 (p v : E) (g : E → ℝ) := fderiv ℝ g p v
abbrev DirectionalAction := @definition_2_2_2

theorem p055_l48 (p v : E) {g h : E → ℝ} (dg : DifferentiableAt ℝ g p)
    (dh : DifferentiableAt ℝ h p) (a : ℝ) :
    definition_2_2_2 p v (fun x => a • g x + h x) =
      a * definition_2_2_2 p v g + definition_2_2_2 p v h := by
  have d : DifferentiableAt ℝ (fun x => a • g x) p := dg.const_smul a
  rw [definition_2_2_2, fderiv_fun_add d dh, fderiv_fun_const_smul dg]
  simp [definition_2_2_2]
abbrev LinearAction := @p055_l48

open MvPolynomial in
theorem exercise_2_2_1 {n : ℕ} (D : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (h : ∀ f g, D (f*g) = D f * eval 0 g + eval 0 f * D g) :
    ∃ v : Fin n → ℝ, ∀ f, D f = ∑ i, v i * eval 0 (pderiv i f) := by
  have one : D 1 = 0 := by have e := h 1 1; simp at e; linarith
  refine ⟨fun i => D (X i),fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    have e : D (C a) = 0 := by
      rw [show (C a : MvPolynomial (Fin n) ℝ) = a • (1 : MvPolynomial (Fin n) ℝ)
        by simp [smul_eq_C_mul],map_smul,one,smul_zero]
    simp [e]
  | add p q hp hq => simp [hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p i _ =>
    rw [h]
    simp [apply_ite constantCoeff,pderiv_mul,pderiv_X,Pi.single_apply,mul_ite,ite_mul,mul_comm,eq_comm]
abbrev PolynomialPointDerivations := @exercise_2_2_1

def definition_2_2_3 (r : E → ℝ) (p : E) := LinearMap.ker (fderiv ℝ r p).toLinearMap
abbrev TangentKernel := @definition_2_2_3

theorem p055_l84 [FiniteDimensional ℝ E] (h : fderiv ℝ r p ≠ 0) :
    finrank ℝ (definition_2_2_3 r p) + 1 = finrank ℝ E :=
  Module.Dual.finrank_ker_add_one_of_ne_zero (f := (fderiv ℝ r p).toLinearMap)
    (fun he => h (ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x))
abbrev TangentCodimensionOne := @p055_l84

theorem p055_l86 {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (g : G → ℝ) (x y : G) :
    y ∈ definition_2_2_3 g x ↔ inner ℝ (gradient g x) y = 0 := by
  rw [inner_gradient_left]; rfl
abbrev GradientNormal := @p055_l86

def p056_l44 (M : Set E) (g : E → F) :=
  ∀ x ∈ M, ∃ G, ContDiffAt ℝ ∞ G x ∧ ∀ᶠ y in 𝓝 x, y ∈ M → G y = g y
abbrev SmoothRestriction := @p056_l44

theorem example_2_2_4 (x v : E × ℝ) :
    v ∈ definition_2_2_3 Prod.snd x ↔ v.2 = 0 := by
  change fderiv ℝ (ContinuousLinearMap.snd ℝ E ℝ) x v = 0 ↔ _
  rw [ContinuousLinearMap.fderiv]; rfl
abbrev FlatTangent := @example_2_2_4

abbrev definition_2_2_5 (E : Type*) := E × E
abbrev AmbientTangentBundle := definition_2_2_5

def p057_l25 (U : Set E) (X : E → E × E) :=
  ContDiffOn ℝ ∞ X U ∧ ∀ p ∈ U, (X p).1 = p
abbrev SmoothSection := @p057_l25

def p057_l37 (M : Set E) : Set (E × E) :=
  {z | z.1 ∈ M ∧ ∀ r, p054_l20 ∞ M z.1 r → z.2 ∈ definition_2_2_3 r z.1}
abbrev HypersurfaceBundle := @p057_l37

def p057_l42 (M : Set E) (X : E → E × E) :=
  p056_l44 M X ∧ ∀ p ∈ M, (X p).1 = p ∧ X p ∈ p057_l37 M
abbrev TangentField := @p057_l42

theorem p057_l43 {f : E → F} {g : F → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p)) (v : E) :
    definition_2_2_2 (f p) (fderiv ℝ f p v) g = definition_2_2_2 p v (g ∘ f) := by
  unfold definition_2_2_2; rw [fderiv_comp p hg hf]; rfl
abbrev PushForwardAction := @p057_l43

theorem p057_l65 (a b : ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ => (x.1 + 2*x.2 + x.1^2,3*x.1 + 4*x.2 + x.1*x.2))
      0 (a,b) = (a+2*b,3*a+4*b) := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := 0)
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := 0)
  have d := ((x.add (y.const_mul 2)).add (x.mul x)).prodMk
    (((x.const_mul 3).add (y.const_mul 4)).add (x.mul y))
  simpa [sq] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (a,b)) d.fderiv
abbrev PolynomialPushForward := p057_l65

lemma local_data (h : p054_l20 ∞ M p r) :
    ContDiffAt ℝ ∞ r p ∧ fderiv ℝ r p ≠ 0 ∧ r p = 0 ∧
      ∀ᶠ x in 𝓝 p, x ∈ M ↔ r x = 0 := by
  obtain ⟨hp,V,hV,_,d,e⟩ := h
  have m := e p (mem_of_mem_nhds hV)
  exact ⟨d.contDiffAt hV,m.1,m.2.mp hp,Eventually.mono hV fun x hx => (e x hx).2⟩

variable [CompleteSpace E]

-- A rank-one correction flattens r while leaving the first jet of the
-- identity unchanged. No smooth division theorem is needed for first jets.
lemma curve_in_level (h : p054_l20 ∞ M p r) (hv : v ∈ definition_2_2_3 r p) :
    ∃ γ : ℝ → E, γ 0 = p ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ M := by
  obtain ⟨dr,ne,r0,eq⟩ := local_data h
  let L := fderiv ℝ r p
  have hn : L.toLinearMap ≠ 0 := fun e => ne (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨u,hu⟩ := LinearMap.surjective hn 1
  change L u = 1 at hu
  let A (x : E) := x + (r x - L (x-p)) • u
  have ap : A p = p := by simp [A,r0]
  have da : HasStrictFDerivAt A ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) p := by
    have hr : HasStrictFDerivAt r L p := dr.hasStrictFDerivAt (by simp)
    have dl : HasStrictFDerivAt (fun x => L (x-p)) L p := by
      simpa only [map_sub] using (L.hasStrictFDerivAt (x := p)).sub_const (L p)
    simpa [A,Pi.add_def] using! (hasStrictFDerivAt_id p (𝕜 := ℝ)).add ((hr.sub dl).smul_const u)
  let B := da.localInverse A (ContinuousLinearEquiv.refl ℝ E) p
  have bp : B p = p := by simpa [B,ap] using da.localInverse_apply_image
  have db : HasFDerivAt B (ContinuousLinearMap.id ℝ E) p := by
    simpa [B,ap] using da.to_localInverse.hasFDerivAt
  let l (t : ℝ) := p + t • v
  have dl : HasDerivAt l v 0 := by simpa [l] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
  have l0 : l 0 = p := by simp [l]
  have dg := (show HasFDerivAt B (ContinuousLinearMap.id ℝ E) (l 0) by rwa [l0]).comp_hasDerivAt 0 dl
  have eg : (B ∘ l) 0 = p := by simp [l0,bp]
  refine ⟨B ∘ l,eg,dg,?_⟩
  have inv : ∀ᶠ x in 𝓝 p, A (B x) = x := by simpa [B,ap] using da.eventually_right_inverse
  have ml : Tendsto l (𝓝 0) (𝓝 p) := by simpa [l0] using dl.continuousAt.tendsto
  have mg : Tendsto (B ∘ l) (𝓝 0) (𝓝 p) := by rw [← eg]; exact dg.continuousAt.tendsto
  filter_upwards [ml.eventually inv,mg.eventually eq] with t et mt
  rw [mt]
  have e := congrArg L et
  change L v = 0 at hv
  simp [A,map_sub,hu,l,hv] at e
  change r (B (p + t • v)) = 0
  linarith

theorem p056_l34 (h : p054_l20 ∞ M p r) (hv : v ∈ definition_2_2_3 r p)
    {f g : E → ℝ} (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p)
    (he : ∀ᶠ x in 𝓝 p, x ∈ M → f x = g x) :
    fderiv ℝ f p v = fderiv ℝ g p v := by
  obtain ⟨γ,e,d,m⟩ := curve_in_level h hv
  have eq : f ∘ γ =ᶠ[𝓝 0] g ∘ γ := by
    filter_upwards [m,d.continuousAt.eventually (e.symm ▸ he)] with t ht he' using he' ht
  rw [← e] at df dg ⊢
  exact (df.hasFDerivAt.comp_hasDerivAt 0 d).unique
    ((dg.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq eq)
abbrev IntrinsicDifferentiation := @p056_l34

lemma tangent_of_vanish (h : p054_l20 ∞ M p r) (hv : v ∈ definition_2_2_3 r p)
    (d : DifferentiableAt ℝ s p) (e : ∀ᶠ x in 𝓝 p, x ∈ M → s x = 0) :
    fderiv ℝ s p v = 0 := by
  simpa using p056_l34 h hv d (differentiableAt_const (c := (0 : ℝ))) e

theorem exercise_2_2_3 (h : p054_l20 ∞ M p r) (h' : p054_l20 ∞ M p s) :
    definition_2_2_3 r p = definition_2_2_3 s p := by
  have aux {a b} (ha : p054_l20 ∞ M p a) (hb : p054_l20 ∞ M p b) :
      definition_2_2_3 a p ≤ definition_2_2_3 b p :=
    fun _ hv => tangent_of_vanish ha hv ((local_data hb).1.differentiableAt (by simp))
      ((local_data hb).2.2.2.mono fun _ hx => hx.mp)
  exact le_antisymm (aux h h') (aux h' h)
abbrev IntrinsicTangent := @exercise_2_2_3

theorem proposition_2_2_6_inclusion {N : Set F} {f : E → F} {g : F → ℝ}
    (h : p054_l20 ∞ M p r) (h' : p054_l20 ∞ N (f p) g)
    (d : DifferentiableAt ℝ f p) (m : MapsTo f M N) :
    MapsTo (fderiv ℝ f p) (definition_2_2_3 r p) (definition_2_2_3 g (f p)) := by
  intro v hv
  have dg := (local_data h').1.differentiableAt (by simp)
  change fderiv ℝ g (f p) (fderiv ℝ f p v) = 0
  rw [← ContinuousLinearMap.comp_apply,← fderiv_comp p dg d]
  exact tangent_of_vanish h hv (dg.comp p d)
    ((d.continuousAt.eventually (local_data h').2.2.2).mono fun _ hx hm => hx.mp (m hm))
abbrev TangentMapInclusion := @proposition_2_2_6_inclusion

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
