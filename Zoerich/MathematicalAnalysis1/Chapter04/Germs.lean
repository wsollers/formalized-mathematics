import Zoerich.MathematicalAnalysis1.Chapter04.Local
import Mathlib.Topology.Germ
import Mathlib.Topology.ContinuousMap.Ideals

namespace Zoerich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set
variable {a b : ℝ}

-- 191:17-22 definition AgreeNear | Neighborhood agreement is the equivalence relation of eventual equality.
theorem p191_l17 (a : ℝ) :
    Equivalence (fun f g : ℝ → ℝ => ∃ U ∈ 𝓝 a, EqOn f g U) := by
  refine ⟨fun f => ⟨univ,univ_mem,eqOn_refl _ _⟩,?_,?_⟩
  · rintro f g ⟨U,h,k⟩; exact ⟨U,h,k.symm⟩
  rintro f g r ⟨U,h,k⟩ ⟨V,i,j⟩
  exact ⟨U ∩ V,inter_mem h i,fun _ x => (k x.1).trans (j x.2)⟩

-- 191:23-25 definition RealGerm | The class is taken at the whole neighborhood filter, not the deleted filter.
abbrev p191_l23 (a : ℝ) := Germ (𝓝 a) ℝ

-- 191:19-25 claim GermEquality | The neighborhood definition agrees with equality in the quotient.
theorem p191_l19 (a : ℝ) (f g : ℝ → ℝ) :
    (f : p191_l23 a) = g ↔ ∃ U ∈ 𝓝 a, EqOn f g U := by
  rw [Germ.coe_eq]
  exact ⟨fun h => ⟨_,h,fun _ i => i⟩,fun ⟨_,h,i⟩ => mem_of_superset h fun _ k => i k⟩

-- 191:26-26 definition GermProperty | Invariant predicates on representatives are exactly predicates factoring through germs.
theorem p191_l26 (a : ℝ) (P : (ℝ → ℝ) → Prop) :
    (∀ f g, f =ᶠ[𝓝 a] g → (P f ↔ P g)) ↔
      ∃ Q : p191_l23 a → Prop, ∀ f : ℝ → ℝ, P f ↔ Q f := by
  constructor
  · intro k
    exact ⟨fun x => ∃ g : ℝ → ℝ, (g : p191_l23 a) = x ∧ P g,fun f =>
      ⟨fun u => ⟨f,rfl,u⟩,fun ⟨g,e,v⟩ => (k g f (Germ.coe_eq.mp e)).mp v⟩⟩
  rintro ⟨Q,t⟩ f g e
  rw [t f,t g,e.germ_eq]

-- 191:27-28 exercise GermArithmetic | Pointwise operations descend to classes; quotient identities use an invertible denominator near a.
theorem exercise_4_2_14_a (a : ℝ) (f g : ℝ → ℝ) :
    (↑(f+g) : p191_l23 a) = ↑f+↑g ∧ (↑(f-g) : p191_l23 a) = ↑f-↑g ∧
    (↑(f*g) : p191_l23 a) = ↑f*↑g ∧ (↑(f/g) : p191_l23 a) = ↑f/↑g ∧
    ((∀ᶠ x in 𝓝 a, g x ≠ 0) → (↑(f/g) : p191_l23 a)*↑g = ↑f) := by
  refine ⟨rfl,rfl,rfl,rfl,fun h => ?_⟩
  exact Germ.coe_eq.mpr (show (f/g)*g =ᶠ[𝓝 a] f from h.mono fun _ hx => div_mul_cancel₀ _ hx)

-- 191:24-25 definition ContinuousGerm | Some representative is continuous throughout a neighborhood.
def p191_l24 (a : ℝ) : Set (p191_l23 a) :=
  {u | ∃ f : ℝ → ℝ, (f : p191_l23 a) = u ∧ ∀ᶠ x in 𝓝 a, ContinuousAt f x}

-- 191:29-30 exercise ContinuousGermOperations | Closure under ring operations and division when the denominator has nonzero value.
theorem exercise_4_2_14_b {u v : p191_l23 a} (h : u ∈ p191_l24 a) (k : v ∈ p191_l24 a) :
    u+v ∈ p191_l24 a ∧ u-v ∈ p191_l24 a ∧ u*v ∈ p191_l24 a ∧
    (v.value ≠ 0 → u/v ∈ p191_l24 a) := by
  obtain ⟨f,rfl,i⟩ := h
  obtain ⟨g,rfl,j⟩ := k
  refine ⟨⟨f+g,rfl,?_⟩,⟨f-g,rfl,?_⟩,⟨f*g,rfl,?_⟩,fun n => ⟨f/g,rfl,?_⟩⟩
  · filter_upwards [i,j] with x p q using p.add q
  · filter_upwards [i,j] with x p q using p.sub q
  · filter_upwards [i,j] with x p q using p.mul q
  have t : ∀ᶠ x in 𝓝 a, g x ≠ 0 := (show ContinuousAt g a from j.self_of_nhds).tendsto.eventually_ne n
  filter_upwards [i,j,t] with x p q r using p.div q r

-- 191:31-32 exercise ContinuousGermRing | The subring inherits associativity, distributivity, unit and commutativity.
def exercise_4_2_14_c (a : ℝ) : Subring (p191_l23 a) where
  carrier := p191_l24 a
  zero_mem' := ⟨fun _ => 0,rfl,Eventually.of_forall fun _ => continuousAt_const⟩
  one_mem' := ⟨fun _ => 1,rfl,Eventually.of_forall fun _ => continuousAt_const⟩
  add_mem' h k := (exercise_4_2_14_b h k).1
  mul_mem' h k := (exercise_4_2_14_b h k).2.2.1
  neg_mem' := by
    rintro _ ⟨f,rfl,i⟩
    exact ⟨-f,rfl,i.mono fun _ h => h.neg⟩

-- 191:33-34 definition IdealAbsorption | An additive subgroup absorbing all ambient multipliers gives an ideal; it need not contain one.
def p191_l33 {R : Type} [CommRing R] (I : AddSubgroup R) (h : ∀ r : R, ∀ x ∈ I, r*x ∈ I) :
    Ideal R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := fun x y => I.add_mem x y
  smul_mem' r x v := h r x v

-- 191:34-35 exercise VanishingGerms | The kernel of evaluation is a proper ideal, consisting precisely of germs vanishing at the center.
theorem exercise_4_2_14_d (a : ℝ) : ∃ I : Ideal (exercise_4_2_14_c a), I ≠ ⊤ ∧
    ∀ u : exercise_4_2_14_c a, u ∈ I ↔ u.val.value = 0 := by
  let φ : exercise_4_2_14_c a →+* ℝ := Germ.valueRingHom.comp (exercise_4_2_14_c a).subtype
  refine ⟨RingHom.ker φ,Ideal.ne_top_iff_one.mpr ?_,fun _ => Iff.rfl⟩
  simp [RingHom.mem_ker]

-- 191:36-37 definition MaximalIdeal | Maximality means being a coatom in the ideal lattice.
abbrev p191_l36 := @Ideal.isMaximal_def

-- 191:37-39 claim IntervalFunctionRing | Continuous interval functions form a commutative ring with pointwise operations.
theorem p191_l37 (a b : ℝ) (f g : C(↥(Icc a b),ℝ)) (x : Icc a b) :
    Nonempty (CommRing C(↥(Icc a b),ℝ)) ∧ (f+g) x = f x+g x ∧ (f*g) x = f x*g x :=
  ⟨⟨inferInstance⟩,rfl,rfl⟩

-- 191:36-39 exercise IntervalMaximalIdeals | All and only the evaluation kernels are maximal; no closedness assumption on the ideal.
theorem exercise_4_2_15 (I : Ideal C(↥(Icc a b),ℝ)) :
    I.IsMaximal ↔ ∃ x : Icc a b, ∀ f : C(↥(Icc a b),ℝ), f ∈ I ↔ f x = 0 := by
  constructor
  · intro h
    letI := h
    obtain ⟨x,e⟩ := (ContinuousMap.ideal_isMaximal_iff I).mp h
    exact ⟨x,fun f => by rw [← e]; exact ContinuousMap.mem_idealOfSet_compl_singleton x f⟩
  rintro ⟨x,k⟩
  have e : I = ContinuousMap.idealOfSet ℝ {x}ᶜ :=
    Ideal.ext fun f => (k f).trans (ContinuousMap.mem_idealOfSet_compl_singleton x f).symm
  rw [e]
  exact ContinuousMap.idealOf_compl_singleton_isMaximal ℝ x

abbrev AgreeNear := @p191_l17
abbrev RealGerm := @p191_l23
abbrev GermEquality := @p191_l19
abbrev GermProperty := @p191_l26
abbrev GermArithmetic := @exercise_4_2_14_a
abbrev ContinuousGerm := @p191_l24
abbrev ContinuousGermOperations := @exercise_4_2_14_b
abbrev ContinuousGermRing := @exercise_4_2_14_c
abbrev IdealAbsorption := @p191_l33
abbrev VanishingGerms := @exercise_4_2_14_d
abbrev MaximalIdeal := @p191_l36
abbrev IntervalFunctionRing := @p191_l37
abbrev IntervalMaximalIdeals := @exercise_4_2_15

end
end Zoerich.MathematicalAnalysis1.Chapter04
