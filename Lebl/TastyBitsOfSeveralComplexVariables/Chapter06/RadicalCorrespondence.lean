import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AnalyticRadical
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.UniformEquations

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function
open scoped Topology

variable {n : ℕ} {p : Space n}

/-- A subvariety germ remembers only the germ of the membership
predicate. In particular the empty germ is allowed. -/
def AnalyticSetGerm (p : Space n) :=
  {g : Germ (𝓝 p) Prop // ∃ X, EquationsAt p X ∧ g = Germ.ofFun (fun x => x ∈ X)}

namespace AnalyticSetGerm

def ofSet {X : Set (Space n)} (a : EquationsAt p X) : AnalyticSetGerm p :=
  ⟨Germ.ofFun (fun x => x ∈ X), X, a, rfl⟩

def ideal (g : AnalyticSetGerm p) : {J : Ideal (O p) // J.IsRadical} :=
  ⟨VanishingIdeal p g.property.choose,
    (p184_l37_injection g.property.choose_spec.1 g.property.choose_spec.1).1⟩

lemma value (g : AnalyticSetGerm p) {X : Set (Space n)}
    (e : g.val = Germ.ofFun (fun x => x ∈ X)) : (ideal g).val = VanishingIdeal p X :=
  p183_l40 (Germ.coe_eq.mp (g.property.choose_spec.2.symm.trans e))

lemma equations {ι : Type} [Fintype ι] {J : Ideal (O p)}
    (A : Presentation p J ι) : EquationsAt p (PresentedZeros A) := by
  obtain ⟨U,hU,o,mem⟩ := mem_nhds_iff.mp (eventually_all.mpr A.d)
  refine ⟨U,range A.f,o,mem,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ x hx
    exact (hU hx i).differentiableWithinAt
  · intro x _
    exact ⟨fun h _ t => by obtain ⟨i,rfl⟩ := t; exact h i,
      fun h i => h _ (mem_range_self i)⟩

lemma bijective : Bijective (ideal (p := p)) := by
  constructor
  · intro g h e
    have same := congrArg Subtype.val e
    obtain ⟨X,a,eg⟩ := g.property
    obtain ⟨Y,b,eh⟩ := h.property
    rw [value g eg,value h eh] at same
    exact Subtype.ext (eg.trans (((p184_l37_injection a b).2.mp same).germ_eq.trans eh.symm))
  · rintro ⟨J,h⟩
    obtain ⟨k,⟨A⟩⟩ := present p J
    exact ⟨ofSet (equations A),Subtype.ext
      ((value _ (X := PresentedZeros A) rfl).trans ((p184_l32 A).trans h.radical))⟩

end AnalyticSetGerm

/-- Lebl's correspondence sends an analytic set germ to its ideal of
vanishing germs. The inverse takes the common zeros of any generators. -/
def p184_l37 (p : Space n) :
    AnalyticSetGerm p ≃ {J : Ideal (O p) // J.IsRadical} :=
  Equiv.ofBijective _ AnalyticSetGerm.bijective
abbrev AnalyticSetRadicalIdealEquivalence := @p184_l37

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
