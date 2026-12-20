import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Zeros
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.AnalyticData
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology ContDiff

section
variable {X Y : Type*} [TopologicalSpace X] {p : X}

abbrev definition_6_1_1 (p : X) (Y : Type*) := Germ (𝓝 p) Y
abbrev FunctionGerm := @definition_6_1_1

abbrev p167_l09 (p : X) : (X → ℂ) →+* Germ (𝓝 p) ℂ := Germ.coeRingHom _
abbrev PointwiseGermOperations := @p167_l09

def exercise_6_1_1 (p : X) (F : Set X → (X → ℂ) → Prop)
    (res : ∀ {U V f}, IsOpen U → IsOpen V → V ⊆ U → F U f → F V f)
    (c : ∀ {U}, IsOpen U → ∀ a, F U (fun _ => a))
    (add : ∀ {U f g}, IsOpen U → F U f → F U g → F U (f+g))
    (mul : ∀ {U f g}, IsOpen U → F U f → F U g → F U (f*g)) :
    Subring (Germ (𝓝 p) ℂ) where
  carrier := {q | ∃ U f, IsOpen U ∧ p ∈ U ∧ F U f ∧ (f : Germ (𝓝 p) ℂ) = q}
  zero_mem' := ⟨univ,_,isOpen_univ,trivial,c isOpen_univ 0,rfl⟩
  one_mem' := ⟨univ,_,isOpen_univ,trivial,c isOpen_univ 1,rfl⟩
  neg_mem' := by
    rintro _ ⟨U,f,o,h,d,rfl⟩
    refine ⟨U,-f,o,h,?_,rfl⟩
    simpa only [show (fun _ : X => (-1 : ℂ)) = -(1 : X → ℂ) from rfl,
      neg_mul,one_mul] using mul o (c o (-1)) d
  add_mem' := by
    rintro _ _ ⟨U,f,o,h,d,rfl⟩ ⟨V,g,v,k,e,rfl⟩
    exact ⟨_,_,o.inter v,⟨h,k⟩,add (o.inter v)
      (res o (o.inter v) inter_subset_left d) (res v (o.inter v) inter_subset_right e),rfl⟩
  mul_mem' := by
    rintro _ _ ⟨U,f,o,h,d,rfl⟩ ⟨V,g,v,k,e,rfl⟩
    exact ⟨_,_,o.inter v,⟨h,k⟩,mul (o.inter v)
      (res o (o.inter v) inter_subset_left d) (res v (o.inter v) inter_subset_right e),rfl⟩
abbrev RestrictedGermSubring := @exercise_6_1_1

abbrev definition_6_1_3 (p : X) := Germ (𝓝 p) Prop
abbrev SetGerm (p : X) := definition_6_1_3 p

theorem p168_l28 (p : X) (A B : Set X) :
    ((Germ.ofFun A : SetGerm p) ≤ (Germ.ofFun B : SetGerm p) ↔ ∀ᶠ x in 𝓝 p, x ∈ A → x ∈ B) ∧
    (Germ.ofFun (A ∩ B : Set X) : SetGerm p) = Germ.map₂ And (Germ.ofFun A) (Germ.ofFun B) ∧
    (Germ.ofFun (A ∪ B : Set X) : SetGerm p) = Germ.map₂ Or (Germ.ofFun A) (Germ.ofFun B) ∧
    (Germ.ofFun (Aᶜ : Set X) : SetGerm p) = Germ.map Not (Germ.ofFun A) :=
  ⟨Iff.rfl,rfl,rfl,rfl⟩
abbrev LocalBooleanOperations := @p168_l28

theorem exercise_6_1_7 {A B C D : Set X} (a : A =ᶠ[𝓝 p] C) (b : B =ᶠ[𝓝 p] D) :
    ((∀ᶠ x in 𝓝 p, x ∈ A → x ∈ B) ↔ ∀ᶠ x in 𝓝 p, x ∈ C → x ∈ D) ∧
    (A ∩ B : Set X) =ᶠ[𝓝 p] (C ∩ D : Set X) ∧ (A ∪ B : Set X) =ᶠ[𝓝 p] (C ∪ D : Set X) ∧
    (Aᶜ : Set X) =ᶠ[𝓝 p] (Cᶜ : Set X) := by
  have e : (Germ.ofFun A : SetGerm p) = Germ.ofFun C := a.germ_eq
  have d : (Germ.ofFun B : SetGerm p) = Germ.ofFun D := b.germ_eq
  rw [← (p168_l28 p A B).1,← (p168_l28 p C D).1,e,d]
  exact ⟨Iff.rfl,Germ.coe_eq.mp (congrArg₂ (Germ.map₂ And) e d),
    Germ.coe_eq.mp (congrArg₂ (Germ.map₂ Or) e d),Germ.coe_eq.mp (congrArg (Germ.map Not) e)⟩
abbrev SetOperationsIndependentOfRepresentatives := @exercise_6_1_7

def p168_l35 (q : Germ (𝓝 p) ℂ) : SetGerm p := q.map (· = 0)
abbrev ZeroGerm := @p168_l35

theorem exercise_6_1_8 {f g : X → ℂ} (h : f =ᶠ[𝓝 p] g) :
    {x | f x = 0} =ᶠ[𝓝 p] ({x | g x = 0} : Set X) :=
  Germ.coe_eq.mp (congrArg p168_l35 h.germ_eq)
abbrev RepresentativeIndependentZeros := @exercise_6_1_8

theorem exercise_6_1_9 (p : X) (f g : X → ℂ) :
    ({x | f x = 0} ∪ {x | g x = 0} : Set X) =ᶠ[𝓝 p] {x | (f*g) x = 0} := by
  apply Eventually.of_forall
  intro x
  exact propext (mul_eq_zero.symm)
abbrev ProductZeroGerm := @exercise_6_1_9
end

theorem exercise_6_1_2 (f : ℝ → ℝ) {W : Set ℝ} (w : W ∈ 𝓝 (0 : ℝ)) :
    ∃ g : ℝ → ℝ, f =ᶠ[𝓝 0] g ∧ ¬ EqOn f g W ∧
      (Continuous f → Continuous g) ∧ (ContDiff ℝ ∞ f → ContDiff ℝ ∞ g) := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp w
  let b := fun x => expNegInvGlue (x - r/4)
  have d : ContDiff ℝ ∞ b := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨f+b,?_,?_,fun h => h.add d.continuous,fun h => h.add d⟩
  · filter_upwards [gt_mem_nhds (by linarith : 0 < r/4)] with x hx
    simp [b,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx.le)]
  · intro e
    have a := e (sub (show r/2 ∈ ball (0:ℝ) r by
      simp [mem_ball,Real.dist_eq,abs_of_pos rp,half_lt_self rp]))
    exact (expNegInvGlue.pos_of_pos (show 0 < r/2-r/4 by linarith)).ne'
      (by simpa [b,eq_comm] using a)
abbrev PerturbBeyondSmallerInterval := exercise_6_1_2

theorem exercise_6_1_3_b :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      ¬ f =ᶠ[𝓝 0] 0 ∧ ¬ g =ᶠ[𝓝 0] 0 ∧ f*g = 0 := by
  refine ⟨expNegInvGlue,fun x => expNegInvGlue (-x),expNegInvGlue.contDiff,
    expNegInvGlue.contDiff.comp contDiff_id.neg,?_,?_,?_⟩
  · intro h
    exact expNegInvGlue.not_analyticAt_zero (analyticAt_const.congr h.symm)
  · intro h
    apply expNegInvGlue.not_analyticAt_zero
    apply (analyticAt_const (v := (0 : ℝ))).congr
    have t : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [t.eventually h] with x hx using by simpa [eq_comm] using hx
  · ext x
    rcases le_total x 0 with h|h
    · simp [expNegInvGlue.zero_of_nonpos h]
    · simp [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr h)]
abbrev SmoothZeroDivisors := exercise_6_1_3_b

theorem p167_l28 : ¬ expNegInvGlue =ᶠ[𝓝 (0:ℝ)] 0 ∧
    ∀ k, iteratedDeriv k expNegInvGlue 0 = 0 :=
  ⟨fun h => expNegInvGlue.not_analyticAt_zero (analyticAt_const.congr h.symm),
    Chapter03.exercise_3_1_7.2.1⟩
abbrev SmoothTaylorKernel := p167_l28

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}

def definition_6_1_2 (p : E) : Subring (Germ (𝓝 p) ℂ) :=
  exercise_6_1_1 p (fun U f => DifferentiableOn ℂ f U)
    (fun _ _ s d => d.mono s) (fun _ c => differentiableOn_const c)
    (fun _ a b => a.add b) (fun _ a b => a.mul b)
abbrev LocalRing := @definition_6_1_2
abbrev O (p : E) := ↥(definition_6_1_2 p)

def germ (p : E) (f : E → ℂ) (h : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) : O p :=
  ⟨f,interior {x | DifferentiableAt ℂ f x},f,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr h,
    fun x hx => (show DifferentiableAt ℂ f x from interior_subset (s := {x | DifferentiableAt ℂ f x}) hx).differentiableWithinAt,rfl⟩

lemma represent (a : O p) :
    ∃ f : E → ℂ, ∃ h : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x, a = germ p f h := by
  obtain ⟨U,f,o,q,d,e⟩ := a.property
  exact ⟨f,(eventually_mem_set.mpr (o.mem_nhds q)).mono fun _ hx =>
    d.differentiableAt (o.mem_nhds hx),Subtype.ext e.symm⟩

def atPoint (p : E) : O p →+* ℂ where
  toFun a := a.val.liftOn (fun f => f p) fun _ _ h => h.eq_of_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨_,_,rfl⟩ := represent a
    obtain ⟨_,_,rfl⟩ := represent b
    rfl
  map_mul' a b := by
    obtain ⟨_,_,rfl⟩ := represent a
    obtain ⟨_,_,rfl⟩ := represent b
    rfl

theorem exercise_6_1_4 (a : O p) : IsUnit a ↔ atPoint p a ≠ 0 := by
  refine ⟨fun h => (h.map (atPoint p)).ne_zero,?_⟩
  obtain ⟨f,d,rfl⟩ := represent a
  intro h
  change f p ≠ 0 at h
  have v := d.self_of_nhds.continuousAt.eventually_ne h
  let b := germ p (fun x => (f x)⁻¹) ((d.and v).mono fun _ hx => hx.1.inv hx.2)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨b,Subtype.ext ?_⟩
  change ((fun x => f x * (f x)⁻¹) : Germ (𝓝 p) ℂ) = Germ.ofFun (fun _ : E => (1 : ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [v] with x hx using mul_inv_cancel₀ hx
abbrev UnitIffNonvanishing := @exercise_6_1_4

theorem exercise_6_1_5_a (a : O p) :
    ∃ U f, IsOpen U ∧ IsConnected U ∧ p ∈ U ∧ DifferentiableOn ℂ f U ∧
      ∀ g : E → ℂ, (g : Germ (𝓝 p) ℂ) = a.val → g =ᶠ[𝓝 p] f := by
  obtain ⟨U,f,o,q,d,e⟩ := a.property
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds q)
  exact ⟨ball p r,f,isOpen_ball,(convex_ball p r).isConnected ⟨p,mem_ball_self h⟩,
    mem_ball_self h,d.mono s,fun _ k => Germ.coe_eq.mp (k.trans e.symm)⟩
abbrev FixedContinuationPatch := @exercise_6_1_5_a

variable {n : ℕ} {z : Space n}

theorem exercise_6_1_3_a (z : Space n) : IsDomain (O z) := by
  letI : Nontrivial (O z) := ⟨⟨0,1,fun e => zero_ne_one
    (show (0:ℂ) = 1 from congrArg (atPoint z) e)⟩⟩
  letI : NoZeroDivisors (O z) := by
    constructor
    intro a b e
    obtain ⟨f,d,rfl⟩ := represent a
    obtain ⟨g,c,rfl⟩ := represent b
    have eq : f*g =ᶠ[𝓝 z] 0 := Germ.coe_eq.mp (congrArg Subtype.val e)
    obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp ((d.and c).and eq)
    have o : IsOpen (ball z r) := isOpen_ball
    have m := o.mem_nhds (mem_ball_self h)
    rcases (exercise_1_2_19 o).1.mp (convex_ball z r).isPreconnected f g
      (of_joint o fun _ t => (s t).1.1.differentiableWithinAt)
      (of_joint o fun _ t => (s t).1.2.differentiableWithinAt)
      (fun _ t => (s t).2) with a|b
    · exact .inl (Subtype.ext (a.eventuallyEq_of_mem m).germ_eq)
    · exact .inr (Subtype.ext (b.eventuallyEq_of_mem m).germ_eq)
  exact NoZeroDivisors.to_isDomain (O z)
abbrev HolomorphicGermDomain := @exercise_6_1_3_a

theorem exercise_6_1_5_b {U V : Set (Space n)} {f g : Space n → ℂ}
    (o : IsOpen U) (v : IsOpen V) (a : z ∈ U) (b : z ∈ V)
    (d : DifferentiableOn ℂ f U) (c : DifferentiableOn ℂ g V) (e : f =ᶠ[𝓝 z] g) :
    EqOn f g (connectedComponentIn (U ∩ V) z) := by
  have i : z ∈ U ∩ V := ⟨a,b⟩
  have w := (o.inter v).connectedComponentIn (x := z)
  have s := connectedComponentIn_subset (U ∩ V) z
  exact p025_l23 ⟨w,isConnected_connectedComponentIn_iff.mpr i⟩
    (of_joint w (d.mono (s.trans inter_subset_left)))
    (of_joint w (c.mono (s.trans inter_subset_right))) (mem_connectedComponentIn i) e
abbrev SameOnCommonComponent := @exercise_6_1_5_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
