import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Forms
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Basis.Prod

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

theorem exercise_2_3_21 (L : E →L[ℝ] ℝ) (h : L ≠ 0) (a : ℝ) :
    p077_l44 {x | L x = a} := by
  let r (x) := L x - a
  have d : fderiv ℝ r = fun _ => L := by ext1 x; simp [r,fderiv_sub_const]
  intro p hp
  refine ⟨r,⟨hp,univ,univ_mem,isOpen_univ,by unfold r; fun_prop,fun x _ =>
    ⟨by rwa [d],sub_eq_zero.symm⟩⟩,fun v => ?_⟩
  simp [p066_l71,p068_l03,p058_l58,d]
abbrev RealHyperplaneFlat := @exercise_2_3_21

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

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
