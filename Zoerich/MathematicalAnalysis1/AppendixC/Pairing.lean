import Zoerich.MathematicalAnalysis1.AppendixC.Contact
import Zoerich.MathematicalAnalysis1.Chapter05.Differential
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Dual.Defs

namespace Zoerich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set
open scoped RealInnerProductSpace

theorem p592_l33 {f : ℝ → ℝ} {I : Set ℝ} {p x : ℝ} (hx : x ∈ interior I)
    (df : DifferentiableAt ℝ f x) (hm : IsMaxOn (fun y => p*y-f y) I x) :
    p = deriv f x ∧ fderiv ℝ f x = Chapter05.PreliminaryDifferential p := by
  have e := p591_l06 hx df hm
  exact ⟨e,by rw [e]; exact df.hasDerivAt.hasFDerivAt.fderiv⟩
abbrev ScalarSlopeAsDifferential := @p592_l33

-- In a normed space the analogous interior argument uses a continuous
-- functional. The purely algebraic definition below needs no topology.
theorem p592_l34 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {x : X} {f : X → ℝ} {p : X →L[ℝ] ℝ}
    (hx : x ∈ interior S) (df : DifferentiableAt ℝ f x)
    (hm : IsMaxOn (fun y => p y-f y) S x) : p = fderiv ℝ f x := by
  have h := hm.isLocalMax (mem_interior_iff_mem_nhds.mp hx)
  exact sub_eq_zero.mp (h.hasFDerivAt_eq_zero (p.hasFDerivAt.sub df.hasFDerivAt))
abbrev InteriorFunctionalIsDifferential := @p592_l34

def pairedDual {X P : Type*} (B : P → X → ℝ) (f : X → ℝ) : Set P × (P → ℝ) :=
  ({p | BddAbove (range fun x => B p x-f x)}, fun p => sSup (range fun x => B p x-f x))

-- (C.9), with the slope vector in the first slot.
def p592_l36 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (f : X → ℝ) :=
  pairedDual (fun p x : X => ⟪p,x⟫) f
abbrev InnerProductLegendrePair := @p592_l36

theorem p592_l38 (f : ℝ → ℝ) : p592_l36 f = YoungDual univ f := by
  simp only [p592_l36, pairedDual, YoungDual, p590_l06, Chapter05.exercise_5_4_8,
    Real.inner_apply, image_univ]
abbrev ScalarPairingSpecialization := @p592_l38

def p592_l49 {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → ℝ) :=
  pairedDual (fun (p : Module.Dual ℝ X) x => p x) f
abbrev AlgebraicLegendrePair := @p592_l49

theorem p592_l51 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → ℝ) (p : X) :
    let L := (innerSL ℝ p).toLinearMap
    (p ∈ (p592_l36 f).1 ↔ L ∈ (p592_l49 f).1) ∧
      (p592_l36 f).2 p = (p592_l49 f).2 L :=
  ⟨Iff.rfl,rfl⟩
abbrev VectorAndFunctionalConjugatesAgree := @p592_l51

theorem p592_l53 {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → ℝ)
    {p : Module.Dual ℝ X} (hp : p ∈ (p592_l49 f).1) :
    IsLUB (range fun x => p x-f x) ((p592_l49 f).2 p) :=
  isLUB_csSup (range_nonempty _) hp
abbrev FiniteDualSpaceSupremum := @p592_l53

end
end Zoerich.MathematicalAnalysis1.AppendixC
