import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Factorial
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Discriminant
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Polynomial Set Function
open scoped Topology nonZeroDivisors
variable {n k : ℕ}
namespace GenericRoots

/-- Clear denominators in a Bézout identity over the fraction
field. The exceptional germ is the product of the two denominators. -/
lemma separate {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [IsIntegrallyClosed R] {P : R[X]} (monic : P.Monic) (irr : Irreducible P) :
    ∃ (a : R) (A B : R[X]), a ≠ 0 ∧ A * P + B * derivative P = C a := by
  let K := FractionRing R
  have irreducible : Irreducible (P.map (algebraMap R K)) :=
    (monic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp irr
  obtain ⟨u,v,bezout⟩ := irreducible.separable
  obtain ⟨c,hc,ea⟩ := IsLocalization.integerNormalization_spec R⁰ u
  obtain ⟨d,hd,eb⟩ := IsLocalization.integerNormalization_spec R⁰ v
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at ea eb
  rw [mem_nonZeroDivisors_iff_ne_zero] at hc hd
  refine ⟨c*d,C d * IsLocalization.integerNormalization R⁰ u,
    C c * IsLocalization.integerNormalization R⁰ v,mul_ne_zero hc hd,?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective _ _)
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,map_C,map_C,map_C,ea,eb,← derivative_map,map_mul,C_mul]
  linear_combination (C (algebraMap R K c) * C (algebraMap R K d)) * bezout

abbrev Families (n : ℕ) := Germ (𝓝 (0 : Space n)) ℂ[X]

def constant (n : ℕ) : BaseRing n →+* Families n where
  toFun a := a.val.map C
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_zero C)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_one C)
  map_add' a b := by
    obtain ⟨f,_,rfl⟩ := represent a
    obtain ⟨g,_,rfl⟩ := represent b
    exact (show (fun x => C (f x + g x)) =ᶠ[𝓝 0] fun x => C (f x) + C (g x) from
      Eventually.of_forall fun _ => map_add C _ _).germ_eq
  map_mul' a b := by
    obtain ⟨f,_,rfl⟩ := represent a
    obtain ⟨g,_,rfl⟩ := represent b
    exact (show (fun x => C (f x * g x)) =ᶠ[𝓝 0] fun x => C (f x) * C (g x) from
      Eventually.of_forall fun _ => map_mul C _ _).germ_eq

def family (n : ℕ) : (BaseRing n)[X] →+* Families n :=
  eval₂RingHom (constant n) (Germ.const X)

lemma represented (a : Families n) : ∃ f : Space n → ℂ[X], a = ↑f :=
  Germ.inductionOn a fun f => ⟨f,rfl⟩

lemma mono (i : ℕ) (f : Space n → ℂ) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x) :
    family n (monomial i (germ 0 f d)) =
      Germ.coeRingHom (𝓝 (0 : Space n)) (fun x => monomial i (f x)) := by
  rw [family,coe_eval₂RingHom,eval₂_monomial]
  exact (show (fun x => C (f x) * X^i) =ᶠ[𝓝 0] fun x => monomial i (f x) from
    Eventually.of_forall fun x => C_mul_X_pow_eq_monomial).germ_eq

lemma derivFamily (P : (BaseRing n)[X]) :
    family n (derivative P) = (family n P).map (derivative (R := ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add A B ha hb =>
    rw [map_add,map_add,map_add,ha,hb]
    obtain ⟨f,hf⟩ := represented (family n A)
    obtain ⟨g,hg⟩ := represented (family n B)
    rw [hf,hg]
    exact (show (fun x => derivative (f x) + derivative (g x)) =ᶠ[𝓝 0]
      fun x => derivative (f x + g x) from Eventually.of_forall fun x => (map_add _ _ _).symm).germ_eq
  | monomial i a =>
    obtain ⟨f,d,rfl⟩ := represent a
    have smooth := d.mono (fun x h => h.mul_const (i : ℂ))
    have coeff : germ 0 f d * (i : BaseRing n) =
        germ 0 (fun x => f x * (i : ℂ)) smooth := by
      apply Subtype.ext
      change (definition_6_1_2 _).subtype (germ 0 f d * (i : BaseRing n)) = _
      rw [map_mul,map_natCast]
      have cast : (i : Germ (𝓝 (0 : Space n)) ℂ) = ↑(fun _ : Space n => (i : ℂ)) :=
        (map_natCast (p167_l09 (0 : Space n)) i).symm
      rw [cast]
      rfl
    rw [derivative_monomial,coeff,mono,mono]
    exact (show (fun x => monomial (i-1) (f x * (i : ℂ))) =ᶠ[𝓝 0]
      fun x => derivative (monomial i (f x)) from
      Eventually.of_forall fun _ => (derivative_monomial _ _).symm).germ_eq

lemma universalFamily (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) :
    family n (X^k + lowPoly c d) =
      Germ.coeRingHom (𝓝 (0 : Space n)) (fun x => universal (c x)) := by
  have eq : (fun x => universal (c x)) =
      (fun _ => (X : ℂ[X])^k) + ∑ i : Fin k, fun x => monomial i.val (c x i) := by
    funext x
    simp [universal,low,Finset.sum_apply]
  rw [eq,lowPoly,map_add,map_pow,map_sum,map_add,map_sum]
  congr 1
  · rw [family,coe_eval₂RingHom,eval₂_X]
    exact (Germ.coe_pow (fun _ : Space n => (X : ℂ[X])) k).symm
  · exact Finset.sum_congr rfl fun i _ => mono _ _ _

/-- Near zero, specialization preserves the cleared identity. At
points where the right hand side is nonzero, all roots are simple. -/
lemma simpleOff (c : Space n → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) :
    ∃ g : Space n → ℂ, ¬ g =ᶠ[𝓝 0] 0 ∧
      ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ g x ∧
        (g x ≠ 0 → (universal (c x)).roots.Nodup) := by
  classical
  letI := (theorem_6_4_2 (0 : Space n)).1
  letI := (theorem_6_4_2 (0 : Space n)).2
  letI : CharZero (BaseRing n) := (atPoint (0 : Space n)).charZero
  obtain ⟨a,A,B,nz,bez⟩ := separate (Preparation.distinguished c d z).1 irr
  obtain ⟨g,dg,rfl⟩ := represent a
  obtain ⟨u,hu⟩ := represented (family n A)
  obtain ⟨v,hv⟩ := represented (family n B)
  have eq := congrArg (family n) bez
  rw [map_add,map_mul,map_mul,hu,hv,derivFamily,universalFamily] at eq
  have rhs : family n (C (germ 0 g dg)) = ↑(fun x => C (g x)) := by
    rw [family,coe_eval₂RingHom,eval₂_C]
    rfl
  rw [rhs] at eq
  have relation : ∀ᶠ x in 𝓝 0,
      u x * universal (c x) + v x * derivative (universal (c x)) = C (g x) :=
    Germ.coe_eq.mp eq
  refine ⟨g,fun eq => nz (Subtype.ext eq.germ_eq),?_⟩
  filter_upwards [dg,relation] with x dx valid
  refine ⟨dx,fun good => ?_⟩
  apply Polynomial.nodup_roots
  refine ⟨C ((g x)⁻¹) * u x,C ((g x)⁻¹) * v x,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,valid,← C_mul,inv_mul_cancel₀ good,map_one]

lemma simple (c : Space n → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) :
    ∃ V S : Set (Space n), IsOpen V ∧ (0 : Space n) ∈ V ∧ IsOpen S ∧
      S ⊆ V ∧ V ⊆ closure S ∧ ∀ x ∈ S, (universal (c x)).roots.Nodup := by
  obtain ⟨g,nz,good⟩ := simpleOff c d z irr
  obtain ⟨r,pr,near⟩ := Metric.mem_nhds_iff.mp good
  let V := Metric.ball (0 : Space n) r
  have dom : Chapter00.Domain V := ⟨Metric.isOpen_ball,Metric.isConnected_ball pr⟩
  have nonzero : ¬ EqOn g 0 V := by
    intro eq
    apply nz
    filter_upwards [dom.1.mem_nhds (show (0 : Space n) ∈ V from Metric.mem_ball_self pr)]
      with x hx using eq hx
  obtain ⟨op,dense⟩ := p178_l08 dom (fun x hx => (near hx).1.differentiableWithinAt) nonzero
  refine ⟨V,regularSet V g,dom.1,Metric.mem_ball_self pr,op.1,inter_subset_left,dense,?_⟩
  exact fun _ hx => (near hx.1).2 hx.2

lemma allLabels (a : Fin k → ℂ) :
    geometricProduct k (range a) = p179_l25 a := by
  classical
  unfold geometricProduct
  split
  next labels =>
    let b := labels.choose
    obtain ⟨inj,im⟩ := labels.choose_spec
    have choose (i) : ∃ j, b j = a i := im.symm.subset (mem_range_self i)
    choose σ hs using choose
    have onto : Surjective σ := by
      intro j
      obtain ⟨i,hi⟩ := im.subset (mem_range_self j)
      exact ⟨i,inj ((hs i).trans hi)⟩
    let perm := Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
    have eq : a = b ∘ perm := funext fun i => (hs i).symm
    exact (p179_l32 b perm).symm.trans (congrArg p179_l25 eq.symm)
  next noLabels =>
    exact (not_ne_iff.mp (mt p180_l09.mp (fun inj => noLabels ⟨a,inj,rfl⟩))).symm
end GenericRoots

/-- The maximum geometric count is the degree. At a collision the
multiple-root product vanishes, just as the geometric extension does. -/
theorem p180_l17 (c : Space n → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) :
    ∃ V S : Set (Space n), IsOpen V ∧ (0 : Space n) ∈ V ∧ IsOpen S ∧
      S ⊆ V ∧ V ⊆ closure S ∧
      (∀ x ∈ S, (universal (c x)).roots.toFinset.card = k) ∧
      ∀ x ∈ V, ∀ a : Fin k → ℂ, Finset.univ.val.map a = (universal (c x)).roots →
        geometricProduct k {w | (universal (c x)).eval w = 0} = p179_l25 a := by
  classical
  obtain ⟨V,S,op,origin,openS,sub,dense,simple⟩ := GenericRoots.simple c d z irr
  refine ⟨V,S,op,origin,openS,sub,dense,?_,?_⟩
  · intro x hx
    have deg := ((universal_distinguished k).2.2.1 (c x) trivial).2
    rw [Multiset.toFinset_card_of_nodup (simple x hx),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,deg]
  intro x _ a all
  have monic := ((universal_distinguished k).2.2.1 (c x) trivial).1
  have eq : {w | (universal (c x)).eval w = 0} = range a := by
    ext w
    change (universal (c x)).IsRoot w ↔ _
    rw [← Polynomial.mem_roots monic.ne_zero,← all]
    simp [mem_range]
  rw [eq,GenericRoots.allLabels]

abbrev IrreducibleDiscriminantsAgree := @p180_l17

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
