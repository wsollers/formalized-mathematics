import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Calculus
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Circles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Set Filter Metric
open scoped Topology Real
variable {f g : ℂ → ℂ} {U V W : Set ℂ} {p : ℂ}

def definition_2_2_7 (f : ℂ → ℂ) (U V : Set ℂ) :=
  BijOn f U V ∧ Holomorphic f U ∧ ∃ g, InvOn g f U V ∧ Holomorphic g V
abbrev Biholomorphism := definition_2_2_7
def p035_l09 (U V : Set ℂ) := ∃ f, Biholomorphism f U V
abbrev Biholomorphic := p035_l09
abbrev p035_l10 (U : Set ℂ) := {f | Biholomorphism f U U}
abbrev Automorphisms := p035_l10

lemma composeBio (b : Biholomorphism f U V) (c : Biholomorphism g V W) :
    Biholomorphism (g ∘ f) U W := by
  obtain ⟨bf,hf,u,iu,hu⟩ := b
  obtain ⟨bg,hg,v,iv,hv⟩ := c
  have m : MapsTo v W V := iv.1.mapsTo bg.surjOn
  exact ⟨bg.comp bf,fun z hz => (hg _ (bf.mapsTo hz)).comp z (hf z hz),u ∘ v,
    ⟨fun z hz => by simp [iv.1 (bf.mapsTo hz),iu.1 hz],
     fun z hz => by simp [iu.2 (m hz),iv.2 hz]⟩,
    fun z hz => (hu _ (m hz)).comp z (hv z hz)⟩

theorem p035_l26 (o : IsOpen U) (h : Holomorphic f U) (k : Holomorphic g V)
    (m : MapsTo f U V) (e : LeftInvOn g f U) (hp : p ∈ U) :
    deriv g (f p) * deriv f p = 1 ∧ deriv f p ≠ 0 ∧
    deriv g (f p) = 1 / deriv f p ∧ deriv f p = 1 / deriv g (f p) := by
  have d := proposition_2_2_2 (h p hp) (k _ (m hp))
  have a : deriv g (f p) * deriv f p = 1 :=
    d.unique ((hasDerivAt_id p).congr_of_eventuallyEq
      ((o.eventually_mem hp).mono fun _ hx => e hx))
  have u := left_ne_zero_of_mul_eq_one a
  have v := right_ne_zero_of_mul_eq_one a
  exact ⟨a,v,(eq_div_iff v).mpr a,(eq_div_iff u).mpr ((mul_comm _ _).trans a)⟩
abbrev InverseDerivativeProduct := @p035_l26

lemma bioOfRegular (o : IsOpen U) (b : BijOn f U V) (h : Holomorphic f U)
    (d : ∀ z ∈ U, deriv f z ≠ 0) : Biholomorphism f U V := by
  refine ⟨b,h,Function.invFunOn f U,b.invOn_invFunOn,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := b.surjOn hy
  have a := ((p027_l15 o).mp h).analyticAt (o.mem_nhds hx)
  exact (a.hasStrictDerivAt.to_local_left_inverse (d x hx)
    ((o.eventually_mem hx).mono fun _ ht => b.invOn_invFunOn.1 ht)).hasDerivAt.differentiableAt

theorem theorem_2_2_8 (o : IsOpen U) (h : Holomorphic f U) (hp : p ∈ U)
    (d : deriv f p ≠ 0) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ V ⊆ U ∧ f '' V = W ∧
      BijOn f V W ∧ ∃ g, InvOn g f V W ∧ ∀ w ∈ W, HasDerivAt g (1 / deriv f (g w)) w := by
  have a := ((p027_l15 o).mp h).analyticAt (o.mem_nhds hp)
  let g := a.hasStrictDerivAt.localInverse f _ p d
  have l : ∀ᶠ x in 𝓝 p, g (f x) = x := a.hasStrictDerivAt.eventually_left_inverse d
  have k := (a.deriv.continuousAt.eventually (isOpen_ne.mem_nhds d))
  obtain ⟨V,sub,ov,hv⟩ := _root_.mem_nhds_iff.mp ((o.eventually_mem hp).and (l.and k))
  have s : V ⊆ U := fun _ hx => (sub hx).1
  have e : LeftInvOn g f V := fun _ hx => (sub hx).2.1
  have strict (x : ℂ) (hx : x ∈ V) := (((p027_l15 o).mp h).analyticAt
    (o.mem_nhds (s hx))).hasStrictDerivAt
  refine ⟨V,f '' V,ov,?_,hv,s,rfl,e.injOn.bijOn_image,g,⟨e,e.rightInvOn_image⟩,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← (strict x hx).map_nhds_eq (sub hx).2.2]
    exact image_mem_map (ov.mem_nhds hx)
  · rintro _ ⟨x,hx,rfl⟩
    rw [e hx,one_div]
    exact ((strict x hx).to_local_left_inverse (sub hx).2.2
      ((ov.eventually_mem hx).mono fun _ ht => e ht)).hasDerivAt
abbrev LocalComplexInverse := @theorem_2_2_8

def extendsOn (U : Set ℂ) (σ : Equiv.Perm U) :=
  ∃ f, Holomorphic f U ∧ ∀ z : U, f z = (σ z : ℂ)

-- Use actual permutations of U, so extensions differing off U represent one element.
def exercise_2_2_13 (U : Set ℂ) : Subgroup (Equiv.Perm U) where
  carrier := {σ | extendsOn U σ ∧ extendsOn U σ⁻¹}
  one_mem' := by
    have h : extendsOn U 1 := ⟨id,fun _ _ => differentiableAt_id,fun _ => rfl⟩
    exact ⟨h,by simpa using h⟩
  inv_mem' := fun h => ⟨h.2,by simpa using h.1⟩
  mul_mem' := by
    have C {σ τ : Equiv.Perm U} (a : extendsOn U σ) (b : extendsOn U τ) :
        extendsOn U (σ*τ) := by
      obtain ⟨f,hf,ef⟩ := a
      obtain ⟨g,hg,eg⟩ := b
      refine ⟨f ∘ g,fun z hz => (hf _ ?_).comp z (hg z hz),fun z => ?_⟩
      · rw [show g z = _ from eg ⟨z,hz⟩]; exact (τ ⟨z,hz⟩).property
      · rw [Function.comp_apply,eg,ef]; rfl
    intro σ τ a b
    exact ⟨C a.1 b.1,by rw [mul_inv_rev]; exact C b.2 a.2⟩
abbrev AutomorphismGroup := exercise_2_2_13

theorem p035_l19 (σ : Equiv.Perm U) :
    σ ∈ AutomorphismGroup U ↔ ∃ f ∈ Automorphisms U, ∀ z : U, f z = (σ z : ℂ) := by
  constructor
  · rintro ⟨⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩
    have l : LeftInvOn g f U := fun z hz => by
      rw [show f z = _ from ef ⟨z,hz⟩,eg]; simp
    have r : RightInvOn g f U := fun z hz => by
      rw [show g z = _ from eg ⟨z,hz⟩,ef]; simp
    exact ⟨f,⟨⟨fun z hz => by rw [show f z = _ from ef ⟨z,hz⟩]; exact (σ ⟨z,hz⟩).property,
      l.injOn,r.surjOn (fun z hz => by rw [show g z = _ from eg ⟨z,hz⟩]; exact (σ⁻¹ ⟨z,hz⟩).property)⟩,
      hf,g,⟨l,r⟩,hg⟩,ef⟩
  · rintro ⟨f,⟨b,hf,g,e,hg⟩,ef⟩
    refine ⟨⟨f,hf,ef⟩,g,hg,fun z => ?_⟩
    have k := e.1 (σ⁻¹ z).property
    rw [ef, show σ (σ⁻¹ z) = z from σ.apply_symm_apply z] at k
    exact k
abbrev AutomorphismMembership := @p035_l19

theorem exercise_2_2_14 (a b : ℂ) (ha : a ≠ 0) :
    (fun z => a*z+b) ∈ Automorphisms univ := by
  have l : LeftInvOn (fun w => (w-b)/a) (fun z => a*z+b) univ :=
    fun z _ => by field_simp; ring
  have r : RightInvOn (fun w => (w-b)/a) (fun z => a*z+b) univ :=
    fun z _ => by field_simp; ring
  exact ⟨⟨fun _ _ => trivial,l.injOn,r.surjOn (fun _ _ => trivial)⟩,fun _ _ => by fun_prop,
    _,⟨l,r⟩,fun _ _ => by fun_prop⟩
abbrev AffineAutomorphism := exercise_2_2_14

def upper : Set ℂ := {z | 0 < z.im}
def disc : Set ℂ := {z | ‖z‖ < 1}
def strip : Set ℂ := {z | 0 < z.im ∧ z.im < π}
def cay (z : ℂ) := (z-I)/(z+I)

theorem p035_l15 : Biholomorphism cay upper disc := by
  let g := fun w : ℂ => I*(w+1)/(1-w)
  have n {z : ℂ} (hz : z ∈ upper) : z+I ≠ 0 := by
    intro h; have a := congrArg im h; simp at a; exact (show 0 < z.im from hz).not_ge (by linarith)
  have m {w : ℂ} (hw : w ∈ disc) : 1-w ≠ 0 := by
    intro h; rw [← sub_eq_zero.mp h] at hw; simp [disc] at hw
  have e (z : ℂ) (hz : z+I ≠ 0) : cay z ∈ disc ↔ z ∈ upper := by
    change ‖(z-I)/(z+I)‖ < 1 ↔ 0 < z.im
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr hz),one_mul,Chapter01.p024_l38]
  have a {w : ℂ} (hw : w ∈ disc) : g w+I ≠ 0 := by
    have eq : g w+I = 2*I/(1-w) := by unfold g; field_simp [m hw]; ring
    rw [eq]; exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (m hw)
  have l : LeftInvOn g cay upper := by
    intro z hz
    have u := m ((e z (n hz)).mpr hz)
    unfold g cay at *
    field_simp [n hz]; ring
  have r : RightInvOn g cay disc := by
    intro w hw
    unfold cay; rw [div_eq_iff (a hw)]; unfold g; field_simp [m hw]; ring
  exact ⟨⟨fun z hz => (e z (n hz)).mpr hz,l.injOn,r.surjOn
    (fun w hw => (e _ (a hw)).mp (by rw [r hw]; exact hw))⟩,
    fun z hz => (differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I) (n hz),
    g,⟨l,r⟩,fun w hw => ((differentiableAt_const I).mul (differentiableAt_id.add_const 1)).div
      ((differentiableAt_const (1:ℂ)).sub differentiableAt_id) (m hw)⟩
abbrev CayleyBiholomorphism := p035_l15

theorem exercise_2_2_15_a : Biholomorphism exp strip upper := by
  have l : LeftInvOn log exp strip :=
    fun z hz => log_exp (by linarith [Real.pi_pos,hz.1]) hz.2.le
  have r : RightInvOn log exp upper :=
    fun z hz => exp_log (fun h => by subst z; simp [upper] at hz)
  have m : MapsTo log upper strip := by
    intro z hz
    have e : 0 < z.im := hz
    rw [strip,mem_setOf,log_im]
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr e.le)
      (fun k => e.ne ((arg_eq_zero_iff.mp k.symm).2.symm)), arg_lt_pi_iff.mpr (Or.inr e.ne')⟩
  exact ⟨⟨fun z hz => by
    change 0 < (exp z).im
    rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2),
    l.injOn,r.surjOn m⟩,fun z _ => (hasDerivAt_exp z).differentiableAt,log,⟨l,r⟩,
    fun z hz => differentiableAt_log (Or.inr (show 0 < z.im from hz).ne')⟩
abbrev StripToHalfPlane := exercise_2_2_15_a

theorem exercise_2_2_15_b : Biholomorphism (cay ∘ exp) strip disc :=
  composeBio exercise_2_2_15_a p035_l15
abbrev StripToDisc := exercise_2_2_15_b

theorem p036_l55 : (∀ z, deriv exp z ≠ 0) ∧ ¬Function.Injective exp ∧
    ∀ w : ℂ, w ≠ 0 → {z | exp z = w}.Infinite := by
  have n : (2:ℂ)*π*I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  refine ⟨fun z => by rw [(hasDerivAt_exp z).deriv]; exact exp_ne_zero _,fun h =>
    n (by simpa using h (exp_periodic 0)),fun w hw => ?_⟩
  let F := fun k : ℤ => log w + k*(2*π*I)
  have i : Function.Injective F := fun a b e => by
    have k : (a:ℂ) = b := mul_right_cancel₀ n (add_left_cancel e)
    exact_mod_cast k
  apply (Set.infinite_range_of_injective i).mono
  rintro _ ⟨k,rfl⟩
  exact (exp_eq_exp_iff_exists_int.mpr ⟨k,rfl⟩).trans (exp_log hw)
abbrev NoninjectiveLocalExponential := p036_l55

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
