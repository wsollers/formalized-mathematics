import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Module.ZMod
import Mathlib.Order.TransfiniteIteration
import Mathlib.SetTheory.Ordinal.Arithmetic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u v w

abbrev group (G : Type u) := Group G
abbrev Group := group
abbrev abelianGroup (G : Type u) := AddCommGroup G
abbrev AbelianGroup := abelianGroup
abbrev ring (R : Type u) := NonUnitalRing R
abbrev Ring := ring
abbrev field (K : Type u) := Field K
abbrev Field := field
abbrev ideal (R : Type u) [NonUnitalCommRing R] := TwoSidedIdeal R
abbrev Ideal := ideal
abbrev vectorSpace (K : Type u) (V : Type v) [_root_.Field K] [AddCommGroup V] := Module K V
abbrev VectorSpace := vectorSpace
abbrev linearIndependence (K : Type u) {V : Type v} [_root_.Field K] [AddCommGroup V]
    [Module K V] {ι : Type w} (b : ι → V) := LinearIndependent K b
abbrev LinearIndependence := @linearIndependence
abbrev basis (ι : Type u) (K : Type v) (V : Type w) [_root_.Field K] [AddCommGroup V]
    [Module K V] := Module.Basis ι K V
abbrev Basis := basis
abbrev maximalIdeal {R : Type u} [CommRing R] (I : _root_.Ideal R) := I.IsMaximal
abbrev MaximalIdeal := @maximalIdeal
abbrev freeAbelianGroup (G : Type u) [AddCommGroup G] := Module.Free ℤ G
abbrev FreeAbelianGroup := freeAbelianGroup
abbrev primaryGroup (p : ℕ) (G : Type u) [AddCommGroup G] := IsPGroup p (Multiplicative G)
abbrev PrimaryGroup := primaryGroup
abbrev pTorsionSubgroup (p : ℕ) (G : Type u) [AddCommGroup G] : AddSubgroup G :=
  (p • AddMonoidHom.id G).ker
abbrev PTorsionSubgroup := pTorsionSubgroup

def ulmFiltration (p : ℕ) (G : Type u) [AddCommGroup G] (α : Ordinal.{u}) : AddSubgroup G :=
  transfiniteIterate (I := OrderDual (AddSubgroup G))
    (fun H => H.map (p • AddMonoidHom.id G)) α ⊥
abbrev UlmFiltration := ulmFiltration

def ulmInvariant (p : ℕ) (G : Type u) [AddCommGroup G] [Fact p.Prime]
    (α : Ordinal.{u}) : Cardinal.{u} :=
  let A := pTorsionSubgroup p G ⊓ ulmFiltration p G α
  let B := (pTorsionSubgroup p G ⊓ ulmFiltration p G (α+1)).comap A.subtype
  letI := QuotientAddGroup.zmodModule (n := p) (H := B) (by
    intro x
    have hx : p • x = (0 : A) := Subtype.ext x.property.1
    rw [hx]
    exact B.zero_mem)
  Module.rank (ZMod p) (A ⧸ B)
abbrev UlmInvariant := ulmInvariant
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
