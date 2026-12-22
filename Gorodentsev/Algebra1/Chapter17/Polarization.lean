import Mathlib.LinearAlgebra.QuadraticForm.Basic

noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
namespace Gorodentsev.Algebra1.Chapter17

theorem p436_l08 (Q : QuadraticForm K V) (a : K) (v : V) : Q (a • v) = (a * a) * Q v :=
  Q.map_smul a v
abbrev DegreeTwoScaling := @p436_l08

abbrev p437_l08 (Q : QuadraticForm K V) := QuadraticMap.associatedHom K Q
abbrev AssociatedPairing := @p437_l08

theorem p437_l05 (Q : QuadraticForm K V) (x : V) : AssociatedPairing Q x x = Q x :=
  QuadraticMap.associated_eq_self_apply K Q x
abbrev RestrictToDiagonal := @p437_l05

theorem p437_l06 (Q : QuadraticForm K V) (x y : V) : AssociatedPairing Q x y = AssociatedPairing Q y x :=
  QuadraticMap.associated_isSymm K Q x y
abbrev SymmetricPairing := @p437_l06

theorem p437_l28 {W : Type*} [AddCommGroup W] [Module K W] (Q : QuadraticForm K V)
    (P : QuadraticForm K W) (f : V →ₗ[K] W) :
    (∀ x y, AssociatedPairing Q x y = AssociatedPairing P (f x) (f y)) ↔ ∀ x, Q x = P (f x) := by
  constructor
  · intro h x
    exact (p437_l05 Q x).symm.trans ((h x x).trans (p437_l05 P (f x)))
  · intro h x y
    simp only [AssociatedPairing, p437_l08, QuadraticMap.associated_apply, h, map_add]
abbrev PreserveFormOrPairing := @p437_l28

end Gorodentsev.Algebra1.Chapter17
