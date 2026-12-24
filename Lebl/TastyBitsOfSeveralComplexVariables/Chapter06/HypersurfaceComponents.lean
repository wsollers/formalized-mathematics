import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Factorial
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PrincipalZeros
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Decomposition

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Set
open scoped Topology
variable {n : ℕ} {p : Space n} {X Y Z : Set (Space n)} {f g : Space n → ℂ}

namespace HypersurfaceComponents

lemma memberOfProduct {J : Ideal (O p)} (prime : J.IsPrime)
    {s : Multiset (O p)} (mem : s.prod ∈ J) : ∃ a ∈ s, a ∈ J := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at mem
    exact (prime.ne_top (J.eq_top_iff_one.mpr mem)).elim
  | @cons a s ih =>
    rw [Multiset.prod_cons] at mem
    rcases prime.mem_or_mem mem with hit | hit
    · exact ⟨a,Multiset.mem_cons_self _ _,hit⟩
    obtain ⟨b,hb,inside⟩ := ih hit
    exact ⟨b,Multiset.mem_cons_of_mem hb,inside⟩

lemma capture (df : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) (nz : germ p f df ≠ 0)
    (a : EquationsAt p Y) (m : p ∈ Y) (irr : ¬ definition_6_7_1 Y p)
    (sub : Below p Y {x | f x = 0}) :
    ∃ (g : Space n → ℂ) (dg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x),
      Irreducible (germ p g dg) ∧ germ p g dg ∣ germ p f df ∧ Below p Y {x | g x = 0} := by
  letI := (theorem_6_4_2 p).1
  letI := (theorem_6_4_2 p).2
  obtain ⟨s,primes,assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors _ nz
  have mem : germ p f df ∈ VanishingIdeal p Y := mem_van.mpr sub
  obtain ⟨q,eq⟩ := assoc.symm.dvd
  have prod : s.prod ∈ VanishingIdeal p Y := by
    rw [eq]
    exact Ideal.mul_mem_right _ _ mem
  obtain ⟨b,hb,inside⟩ := memberOfProduct (exercise_6_7_1_forward a m irr) prod
  obtain ⟨g,dg,rfl⟩ := represent b
  exact ⟨g,dg,(primes _ hb).irreducible,(Multiset.dvd_prod hb).trans assoc.dvd,
    mem_van.mp inside⟩

lemma ideal (dg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x)
    (irr : Irreducible (germ p g dg)) :
    VanishingIdeal p {x | g x = 0} = Ideal.span {germ p g dg} ∧
      ¬ definition_6_7_1 {x | g x = 0} p := by
  letI := (theorem_6_4_2 p).1
  letI := (theorem_6_4_2 p).2
  have prime := (Ideal.span_singleton_prime irr.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp irr)
  let A : Presentation p (Ideal.span {germ p g dg}) Unit :=
    ⟨fun _ => g,fun _ => dg,by simp⟩
  have eq : PresentedZeros A = {x | g x = 0} := by
    ext x
    simp [PresentedZeros,p183_l46,A]
  have van := exercise_6_6_5 inferInstance A
  rw [prime.radical,eq] at van
  have hit : g p = 0 := by
    by_contra h
    exact irr.not_isUnit ((exercise_6_1_4 _).mpr h)
  exact ⟨van,(exercise_6_7_1 (equation_germ dg) hit).mpr (van.symm ▸ prime)⟩

lemma included (df : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x)
    (dg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x) (dvd : germ p g dg ∣ germ p f df) :
    Below p {x | g x = 0} {x | f x = 0} := by
  have mem : germ p g dg ∈ VanishingIdeal p {x | g x = 0} :=
    mem_van.mpr (Eventually.of_forall fun _ => id)
  obtain ⟨a,eq⟩ := dvd
  apply (mem_van (f := f) (d := df)).mp
  rw [eq]
  exact Ideal.mul_mem_right _ _ mem
end HypersurfaceComponents
open HypersurfaceComponents

/-- A maximal irreducible subgerm is the zero germ of a prime
factor. Conversely any irreducible germ containing such a zero germ
is trapped inside the zero germ of an associate. -/
theorem p194_l18 (df : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) (nz : germ p f df ≠ 0) :
    p194_l17 {x | f x = 0} Y p ↔
    ∃ (g : Space n → ℂ) (dg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x),
      Irreducible (germ p g dg) ∧ germ p g dg ∣ germ p f df ∧ Y =ᶠ[𝓝 p] {x | g x = 0} := by
  constructor
  · rintro ⟨a,m,irr,sub,maximal⟩
    obtain ⟨g,dg,prime,dvd,cover⟩ := capture df nz a m irr sub
    exact ⟨g,dg,prime,dvd,(maximal _ (equation_germ dg) (ideal dg prime).2
      cover (included df dg dvd)).symm⟩
  rintro ⟨g,dg,prime,dvd,eq⟩
  have analytic : EquationsAt p Y := by
    obtain ⟨V,F,o,h,d,l⟩ := equation_germ dg
    obtain ⟨W,s,w,m⟩ := _root_.mem_nhds_iff.mp eq
    exact ⟨_,F,o.inter w,⟨h,m⟩,fun _ i => (d _ i).mono inter_subset_left,
      fun x hx => (iff_of_eq (s hx.2)).trans (l x hx.1)⟩
  have root : p ∈ {x | g x = 0} := by
    by_contra bad
    exact prime.not_isUnit ((exercise_6_1_4 _).mpr bad)
  have m : p ∈ Y := Eq.mpr eq.self_of_nhds root
  have sub : Below p Y {x | g x = 0} := eq.mono fun _ e => Eq.mp e
  have van := p183_l40 eq
  obtain ⟨principal,irr⟩ := ideal dg prime
  have irreducible := (exercise_6_7_1 analytic m).mpr
    (van.symm ▸ exercise_6_7_1_forward (equation_germ dg) root irr)
  refine ⟨analytic,m,irreducible,sub.trans (included df dg dvd),?_⟩
  intro Z b i y larger
  obtain ⟨h,dh,ph,_,cover⟩ := capture df nz b (y.self_of_nhds m) i larger
  have mem : germ p h dh ∈ VanishingIdeal p Y :=
    mem_van.mpr (Below.trans y cover)
  rw [van,principal,Ideal.mem_span_singleton] at mem
  have reverse := cover.trans (included dg dh (prime.dvd_symm ph mem))
  filter_upwards [reverse,y,eq] with x r v e using propext ⟨fun hx => Eq.mpr e (r hx),v⟩

abbrev ComponentsOfHypersurface := @p194_l18

/-- Associate factors, including repeated copies, index exactly one
component. Nonassociate prime factors have distinct zero germs. -/
theorem sameHypersurfaceComponent (df : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x)
    (dg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x)
    (a : Irreducible (germ p f df)) (b : Irreducible (germ p g dg)) :
    {x | f x = 0} =ᶠ[𝓝 p] {x | g x = 0} ↔ Associated (germ p f df) (germ p g dg) := by
  letI := (theorem_6_4_2 p).1
  rw [← (p184_l37_injection (equation_germ df) (equation_germ dg)).2,
    (ideal df a).1,(ideal dg b).1,Ideal.span_singleton_eq_span_singleton]

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
