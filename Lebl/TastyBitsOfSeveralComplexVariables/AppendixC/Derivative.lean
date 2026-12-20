import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Exterior
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Quotient.Defs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function Module
open scoped ContDiff Topology
variable {n k m : ℕ} {U : Set (R n)} {x : R n}
  {form η : R n → A n} {f g : R n → ℂ}

def pd (i : Fin n) (f : R n → ℂ) (x : R n) :=
  fderiv ℝ f x (Pi.single i 1)

def part (i : Fin n) (form : R n → A n) (x : R n) :=
  ∑ S, pd i (fun y => (basis n).coord S (form y)) x • basis n S

def p223_l02 (form : R n → A n) (x : R n) := ∑ i, dx i * part i form x
abbrev ExteriorDerivative := @p223_l02
abbrev D := @p223_l02

lemma pd_smooth (o : IsOpen U) (h : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (pd i f) U :=
  (h.fderiv_of_isOpen o (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const

lemma part_term (d : DifferentiableAt ℝ f x) (a : A n) (i : Fin n) :
    part i (fun y => f y • a) x = pd i f x • a := by
  have e (S : Finset (Fin n)) :
      pd i (fun y => (basis n).coord S (f y • a)) x =
        pd i f x * (basis n).repr a S := by
    simp only [pd,map_smul,smul_eq_mul,fderiv_mul_const d,ContinuousLinearMap.smul_apply,
      Basis.coord_apply,mul_comm]
  unfold part
  simp only [e,mul_smul,← Finset.smul_sum,Basis.sum_repr]

theorem p223_l05 (d : DifferentiableAt ℝ f x) (a : A n) :
    D (fun y => f y • a) x = ∑ i, pd i f x • (dx i * a) := by
  simp only [D,p223_l02,part_term d,mul_smul_comm]
abbrev DifferentiateOneTerm := @p223_l05

theorem p223_l08 (d : DifferentiableAt ℝ f x) (I : Fin k → Fin n) :
    D (fun y => f y • blade I) x =
      ∑ i, pd i f x • blade (Matrix.vecCons i I) := by
  rw [p223_l05 d]
  apply Finset.sum_congr rfl
  intro i _
  simp [blade,ExteriorAlgebra.ιMulti_succ_apply,dx,Matrix.vecTail,Function.comp_def]
abbrev PrependCoordinate := @p223_l08

lemma d_local (e : form =ᶠ[𝓝 x] η) : D form x = D η x := by
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold part
  apply Finset.sum_congr rfl
  intro S _
  have q := e.fun_comp ((basis n).coord S)
  unfold pd
  exact congrArg (fun L : R n →L[ℝ] ℂ => L (Pi.single i 1) • basis n S) q.fderiv_eq

lemma smooth_at (o : IsOpen U) (h : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (h.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)

theorem p223_l15 (o : IsOpen U) (a : Smooth U k form) (b : Smooth U k η) (hx : x ∈ U) :
    D (form + η) x = D form x + D η x := by
  have e (i : Fin n) : part i (form + η) x = part i form x + part i η x := by
    unfold part pd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Pi.add_apply,map_add,fderiv_fun_add
      (smooth_at o (smooth_coord a ((basis n).coord S)) hx)
      (smooth_at o (smooth_coord b ((basis n).coord S)) hx),ContinuousLinearMap.add_apply,add_smul]
  simp only [D,p223_l02,e,mul_add,Finset.sum_add_distrib]
abbrev ExteriorAdd := @p223_l15

theorem p223_l15_scalar (o : IsOpen U) (a : Smooth U k form) (hx : x ∈ U) (z : ℂ) :
    D (z • form) x = z • D form x := by
  have e (i : Fin n) : part i (z • form) x = z • part i form x := by
    unfold part pd
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,fderiv_const_mul
      (smooth_at o (smooth_coord a ((basis n).coord S)) hx),ContinuousLinearMap.smul_apply,
      mul_smul]
  simp only [D,p223_l02,e,mul_smul_comm,Finset.smul_sum]
abbrev ExteriorScalar := @p223_l15_scalar

lemma smooth_sum {ι : Type} (s : Finset ι) (v : ι → R n → A n)
    (h : ∀ i, Smooth U k (v i)) : Smooth U k (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using! p220_l16.term (U := U) (k := k) (f := fun _ => (0:ℂ))
      contDiffOn_const ((Grade n k).zero_mem)
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact .add (h a) ih

lemma d_sum {ι : Type} (o : IsOpen U) (hx : x ∈ U) (s : Finset ι)
    (v : ι → R n → A n) (h : ∀ i, Smooth U k (v i)) :
    D (∑ i ∈ s, v i) x = ∑ i ∈ s, D (v i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D,p223_l02,part,pd]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,p223_l15 o (h a) (smooth_sum s v h) hx,ih]

theorem p223_l03 (o : IsOpen U) (h : Smooth U k form) :
    ∃ v, Smooth U (k+1) v ∧ EqOn (D form) v U := by
  induction h with
  | @term f a hf ha =>
    let v (i : Fin n) (x : R n) := pd i f x • (dx i * a)
    refine ⟨∑ i, v i,smooth_sum _ v (fun i => .term (pd_smooth o hf i) ?_),?_⟩
    · rw [add_comm]; exact mul_grade (dx_grade i) ha
    intro x hx
    rw [p223_l05 (smooth_at o hf hx),Finset.sum_apply]
  | add ha hb ia ib =>
    obtain ⟨a,sa,ea⟩ := ia
    obtain ⟨b,sb,eb⟩ := ib
    exact ⟨a+b,.add sa sb,fun x hx => by rw [p223_l15 o ha hb hx,ea hx,eb hx]; rfl⟩
abbrev ExteriorRaisesDegree := @p223_l03

lemma part_product (o : IsOpen U) (h : Smooth U k form) (b : Smooth U m η)
    (i : Fin n) (hx : x ∈ U) :
    part i (Wedge form η) x = part i form x * η x + form x * part i η x := by
  have add {l : ℕ} {u v : R n → A n} (a : Smooth U l u) (b : Smooth U l v) :
      part i (u+v) x = part i u x + part i v x := by
    unfold part pd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Pi.add_apply,map_add,fderiv_fun_add
      (smooth_at o (smooth_coord a ((basis n).coord S)) hx)
      (smooth_at o (smooth_coord b ((basis n).coord S)) hx),ContinuousLinearMap.add_apply,add_smul]
  induction h with
  | @term f a hf ha =>
    induction b with
    | @term g y hg hy =>
      have df := smooth_at o hf hx
      have dg := smooth_at o hg hx
      have e : Wedge (fun z => f z • a) (fun z => g z • y) = fun z => (f z*g z) • (a*y) := by
        funext z; simp [Wedge,p220_l03,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (f z)]
      rw [e,part_term (df.fun_mul dg),part_term df,part_term dg]
      simp only [pd,fderiv_fun_mul df dg,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,add_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
      rw [mul_comm (g x),add_comm,mul_comm (f x)]
    | @add u v hu hv iu iv =>
      let w := fun z => f z • a
      have hw : Smooth U k w := .term hf ha
      have e : Wedge w (u+v) = Wedge w u + Wedge w v := funext fun _ => mul_add _ _ _
      rw [e,add (p220_l06 hw hu) (p220_l06 hw hv),iu,iv,add hu hv,Pi.add_apply,mul_add,mul_add]
      abel
  | @add u v hu hv iu iv =>
    have e : Wedge (u+v) η = Wedge u η + Wedge v η := funext fun _ => add_mul _ _ _
    rw [e,add (p220_l06 hu b) (p220_l06 hv b),iu,iv,add hu hv,Pi.add_apply,add_mul,add_mul]
    abel

theorem p223_l39 (o : IsOpen U) (h : Smooth U k form) (b : Smooth U m η) (hx : x ∈ U) :
    D (Wedge form η) x = D form x * η x + (-1:ℂ)^k • (form x * D η x) := by
  unfold D p223_l02
  rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have sign := p220_l14 (dx_grade i) (homogeneous h x)
  rw [one_mul] at sign
  rw [part_product o h b i hx,mul_add,← mul_assoc,← mul_assoc,sign,smul_mul_assoc,
    mul_assoc (form x) (dx i) (part i η x)]
abbrev GradedLeibniz := @p223_l39

lemma mixed (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    pd i (pd j f) x = pd j (pd i f) x := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have t (v : Fin n) : HasFDerivAt (pd v f) (H.flip (Pi.single v 1)) x := by
    unfold pd
    simpa [H] using! (d.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single v 1 : R n) x)
  change fderiv ℝ (pd j f) x (Pi.single i 1) = fderiv ℝ (pd i f) x (Pi.single j 1)
  rw [(t j).fderiv,(t i).fderiv]
  exact hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) _ _

theorem p223_l41 (o : IsOpen U) (h : Smooth U k form) (hx : x ∈ U) :
    D (D form) x = 0 := by
  induction h with
  | @term f a hf ha =>
    let v (i : Fin n) (x : R n) := pd i f x • (dx i * a)
    have hv (i) : Smooth U (1+k) (v i) :=
      .term (pd_smooth o hf i) (mul_grade (dx_grade i) ha)
    have e : EqOn (D (fun y => f y • a)) (∑ i, v i) U := by
      intro y hy; rw [p223_l05 (smooth_at o hf hy),Finset.sum_apply]
    rw [d_local (e.eventuallyEq_of_mem (o.mem_nhds hx)),d_sum o hx _ v hv]
    let F (i j : Fin n) := pd j (pd i f) x • (dx j * (dx i * a))
    have anti (i j) : F i j + F j i = 0 := by
      unfold F
      rw [mixed (hf.contDiffAt (o.mem_nhds hx)) j i,← mul_assoc,← mul_assoc,
        (p220_l32 j i).1,neg_mul,smul_neg,neg_add_cancel]
    have e' (i) : D (v i) x = ∑ j, F i j := p223_l05 (smooth_at o (pd_smooth o hf i) hx) _
    simp only [e']
    suffices (2:ℂ) • (∑ i, ∑ j, F i j) = 0 by exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [two_smul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,anti,Finset.sum_const_zero]
  | @add u t a b ia ib =>
    obtain ⟨v,sv,ev⟩ := p223_l03 o a
    obtain ⟨w,sw,ew⟩ := p223_l03 o b
    have eq : EqOn (D (u + t)) (v+w) U := fun y hy =>
      (p223_l15 o a b (x := y) hy).trans (congrArg₂ (· + ·) (ev hy) (ew hy))
    rw [d_local (eq.eventuallyEq_of_mem (o.mem_nhds hx)),p223_l15 o sv sw hx,
      ← d_local (ev.eventuallyEq_of_mem (o.mem_nhds hx)),
      ← d_local (ew.eventuallyEq_of_mem (o.mem_nhds hx)),ia,ib,zero_add]
abbrev ExteriorSquareZero := @p223_l41

-- Zero off the domain selects a representative without imposing any
-- regularity across the frontier. The differential is evaluated only on U.
def sections (U : Set (R n)) (k : ℕ) : Submodule ℂ (R n → A n) where
  carrier := {form | Smooth U k form ∧ ∀ x ∉ U, form x = 0}
  zero_mem' := by
    refine ⟨?_,fun _ _ => rfl⟩
    simpa using! p220_l16.term (U := U) (k := k) (f := fun _ => (0:ℂ))
      contDiffOn_const (Grade n k).zero_mem
  add_mem' := fun ha hb =>
    ⟨.add ha.1 hb.1,fun x hx => by simp [ha.2 x hx,hb.2 x hx]⟩
  smul_mem' := by
    intro z form h
    refine ⟨?_,fun x hx => by simp [h.2 x hx]⟩
    have hs := h.1
    clear h
    induction hs with
    | @term f a hf ha =>
      simpa only [Pi.smul_def,smul_smul]
        using p220_l16.term ((contDiffOn_const (c := z)).mul hf) ha
    | add _ _ i j => rw [smul_add]; exact .add i j

lemma cut (h : Smooth U k form) : U.indicator form ∈ sections U k := by
  classical
  refine ⟨?_,fun x hx => indicator_of_notMem hx _⟩
  induction h with
  | @term f a hf ha =>
    have e : U.indicator (fun x => f x • a) = fun x => U.indicator f x • a := by
      funext x; by_cases hx : x ∈ U <;> simp [hx]
    rw [e]
    exact .term (hf.congr fun _ hx => indicator_of_mem hx _) ha
  | add _ _ i j => rw [indicator_add']; exact .add i j

def differential (o : IsOpen U) (k : ℕ) : sections U k →ₗ[ℂ] sections U (k+1) where
  toFun a := ⟨U.indicator (D a.val),by
    obtain ⟨v,sv,e⟩ := p223_l03 o a.property.1
    rw [show U.indicator (D a.val) = U.indicator v by
      funext x; by_cases hx : x ∈ U
      · simp [hx,e hx]
      simp [hx]]
    exact cut sv⟩
  map_add' a b := by
    apply Subtype.ext
    change U.indicator (D (a.val + b.val)) = U.indicator (D a.val) + U.indicator (D b.val)
    funext x; by_cases hx : x ∈ U
    · simp [hx,p223_l15 o a.property.1 b.property.1 hx]
    simp [hx]
  map_smul' z a := by
    apply Subtype.ext
    change U.indicator (D (z • a.val)) = z • U.indicator (D a.val)
    funext x; by_cases hx : x ∈ U
    · simp [hx,p223_l15_scalar o a.property.1 hx]
    simp [hx]

theorem p223_l43_local (o : IsOpen U) (k : ℕ) :
    (differential o (k+1)).comp (differential o k) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext x
  change U.indicator (D (U.indicator (D a.val))) x = 0
  by_cases hx : x ∈ U
  · have e : U.indicator (D a.val) =ᶠ[𝓝 x] D a.val := by
      filter_upwards [o.mem_nhds hx] with y hy using indicator_of_mem hy _
    rw [indicator_of_mem hx,d_local e,p223_l41 o a.property.1 hx]
  exact indicator_of_notMem hx _
abbrev CoordinateDeRhamComplex := @p223_l43_local

theorem p223_l51 (o : IsOpen U) : differential o n = 0 := by
  apply LinearMap.ext
  intro a
  exact Subtype.ext (p221_l60 (differential o n a).property.1 (Nat.lt_succ_self _))
abbrev TerminalDifferentialZero := @p223_l51

section Cohomology
variable {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  [Module ℝ E] [Module ℝ F] [Module ℝ G]

def coboundaries (u : E →ₗ[ℝ] F) (v : F →ₗ[ℝ] G) : Submodule ℝ (LinearMap.ker v) :=
  (LinearMap.range u).comap (LinearMap.ker v).subtype

def p223_l53 (u : E →ₗ[ℝ] F) (v : F →ₗ[ℝ] G) (_ : v.comp u = 0) :=
  (LinearMap.ker v) ⧸ coboundaries u v
abbrev Cohomology := @p223_l53

theorem p223_l57 (u : E →ₗ[ℝ] F) (v : F →ₗ[ℝ] G) (h : v.comp u = 0)
    (η : LinearMap.ker v) :
    (Submodule.Quotient.mk η : Cohomology u v h) = 0 ↔ ∃ form, u form = η.val :=
  Submodule.Quotient.mk_eq_zero _
abbrev SolvabilityCriterion := @p223_l57

theorem p223_l52 (v : F →ₗ[ℝ] G) :
    coboundaries (0 : (Fin 0 → ℝ) →ₗ[ℝ] F) v = ⊥ := by
  ext x
  rw [Submodule.mem_bot]
  constructor
  · rintro ⟨y,hy⟩
    exact Subtype.ext hy.symm
  rintro rfl
  exact ⟨0,rfl⟩
abbrev InitialImageZero := @p223_l52
end Cohomology

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
