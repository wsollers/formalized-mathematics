import Tao.Analysis2.Chapter06.InverseDerivative
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Calculus used in §§6.7–8. The partial derivative definition
of C¹ on an open set is equivalent to having a total derivative
whose value on each fixed vector varies continuously. We use
the latter form when translating and composing maps. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p]
variable {E : Set (RowVector n)} {F : Set (RowVector m)} {x : RowVector n}
variable {f L : RowVector n → RowVector m} {g K : RowVector m → RowVector p}
variable {A : RowVector n → RowVector n → RowVector m}

structure DerivativeField (E : Set (RowVector n)) (f : RowVector n → RowVector m)
    (A : RowVector n → RowVector n → RowVector m) : Prop where
  domain : IsOpen E
  derivative : ∀ x ∈ E, HasTotalDerivative E f x (A x)
  continuous : ∀ v, ContinuousOn (fun x => A x v) E

theorem continuousDerivativeField (ho : IsOpen E) :
    ContinuouslyDifferentiable E f ↔ ∃ A, DerivativeField E f A := by
  constructor
  · rintro ⟨D,hp,hc⟩
    refine ⟨partialLinearization D,ho,fun x hx => ?_,fun v => ?_⟩
    · exact theorem_6_3_8 (Subset.rfl) (ho.interior_eq.symm ▸ hx : x ∈ interior E) hp
        (fun j => hc j x hx)
    · exact continuousOn_finsetSum _ fun j _ => (show ContinuousOn (fun _ => v j) E from continuousOn_const).smul (hc j)
  · rintro ⟨A,h⟩
    refine ⟨fun j x => A x (basisRow j),fun j x hx => ?_,fun j => h.continuous (basisRow j)⟩
    exact (p137_l29 (by rwa [ho.interior_eq]) (h.derivative x hx) j).1

theorem DerivativeField.continuousOn (h : DerivativeField E f A) : ContinuousOn f E :=
  fun x hx => continuousWithinDerivative (h.derivative x hx)

theorem DerivativeField.restrict (h : DerivativeField E f A) {U : Set (RowVector n)}
    (ho : IsOpen U) (hs : U ⊆ E) : DerivativeField U f A :=
  ⟨ho,fun x hx => derivativeInterior (by rw [h.domain.interior_eq]; exact hs hx)
    (h.derivative x (hs hx)) (by rwa [ho.interior_eq]),fun v => (h.continuous v).mono hs⟩

theorem interiorFDeriv (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L) :
    HasFDerivAt f (asContinuousLinearMap hd.2.2.1) x :=
  ((totalDerivativeBridge hd.1 hd.2.1 hd.2.2.1).mp hd).hasFDerivAt
    (mem_interior_iff_mem_nhds.mp hx)

theorem totalOfFDeriv (hx : x ∈ interior E) (hL : LinearTransformation L)
    (hd : HasFDerivAt f (asContinuousLinearMap hL) x) :
    HasTotalDerivative E f x L :=
  (totalDerivativeBridge (interior_subset hx) (interiorAccumulation hx) hL).mpr
    hd.hasFDerivWithinAt

theorem interiorChain (hx : x ∈ interior E) (hf : HasTotalDerivative E f x L)
    (hy : f x ∈ interior F) (hg : HasTotalDerivative F g (f x) K) :
    HasTotalDerivative E (g ∘ f) x (K ∘ L) := by
  have h := relativeChain (mapsTo_univ f univ)
    (derivativeInterior hx hf (U := univ) (by simp))
    (derivativeInterior hy hg (U := univ) (by simp))
  exact derivativeInterior (by simp) h hx

theorem translatedInput (hx : x ∈ interior E) (y : RowVector n) :
    HasTotalDerivative E (fun z => y+z) x id :=
  totalOfFDeriv hx (example_6_1_9 n).2.2 ((hasFDerivAt_id _).const_add y)

theorem shiftedOutput (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L)
    (y : RowVector m) : HasTotalDerivative E (fun z => f z - y) x L :=
  totalOfFDeriv hx hd.2.2.1 ((interiorFDeriv hx hd).sub_const y)

theorem translatedOutput (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L)
    (y : RowVector m) : HasTotalDerivative E (fun z => y + f z) x L :=
  totalOfFDeriv hx hd.2.2.1 ((interiorFDeriv hx hd).const_add y)

end

end Tao.Analysis2.Chapter06
