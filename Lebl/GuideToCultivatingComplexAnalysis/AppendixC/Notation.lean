import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Restrict
import Mathlib.Order.Filter.AtTopBot.Map

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixC
open Filter Set
open scoped Topology

abbrev p294_l02 := Chapter01.RealAxisAndImaginaryUnit
abbrev RealEmbeddingAndImaginaryUnit := p294_l02

abbrev p294_l03 := Chapter01.PositiveIntegers
abbrev PositiveIndices := p294_l03

abbrev p294_l03_int := ℤ
abbrev Integers := p294_l03_int

abbrev p294_l04 := Set.range ((↑) : ℚ → ℝ)
abbrev RationalReals := p294_l04

abbrev p294_l05 := @Set.mem_sdiff
abbrev DifferenceMembership := @p294_l05

abbrev p294_l06 := @Set.compl_eq_univ_sdiff
abbrev AmbientComplement := @p294_l06

abbrev p294_l07 := @closure
abbrev TopologicalClosure := @p294_l07

abbrev p294_l07_frontier := @frontier
abbrev BoundarySet := @p294_l07_frontier

abbrev p294_l08 (U : Set ℂ) (γ : Chapter03.Track univ) :=
  Chapter04.OrientedBoundary U [(1, γ)]
abbrev PositiveBoundaryPath := p294_l08

abbrev p294_l09 := @interior
abbrev TopologicalInterior := @p294_l09

variable {X Y : Type*}

abbrev p294_l10 := @Set.mem_image
abbrev DirectImageMembership := @p294_l10

abbrev p294_l11 := @Set.mem_preimage
abbrev PreimageMembership := @p294_l11

abbrev p294_l12 (f : X → Y) (y : Y) (x : X) : x ∈ f ⁻¹' {y} ↔ f x = y :=
  Set.mem_singleton_iff (a := f x) (b := y)
abbrev FibreMembership := @p294_l12

abbrev p294_l12_inv (f : X → Y) (hf : Function.Bijective f) : Y → X :=
  (Equiv.ofBijective f hf).symm
abbrev InverseOfBijection := @p294_l12_inv

abbrev p294_l16 (f : X → Y) (S : Set X) :
    (S.restrict f : S → Y) = fun x : S ↦ f x :=
  Set.restrict_eq f S
abbrev RestrictionFormula := @p294_l16

abbrev p294_l17 := Chapter02.X
abbrev HorizontalPartialAt := p294_l17

abbrev p294_l24 := @funext_iff
abbrev IdenticalFunctions := @p294_l24

abbrev p294_l27 := @Function.comp_apply
abbrev CompositionValue := @p294_l27

abbrev p294_l32 [LinearOrder X] [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (a : X) (b : Y) := Tendsto f (𝓝[<] a) (𝓝 b)
abbrev LimitFromBelow := @p294_l32

abbrev p294_l41 [LinearOrder X] [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (a : X) (b : Y) := Tendsto f (𝓝[>] a) (𝓝 b)
abbrev LimitFromAbove := @p294_l41

abbrev p294_l50 (E : Type*) := PositiveIndices → E
abbrev OneBasedSequence := p294_l50

theorem p294_l51 [TopologicalSpace X] (x : OneBasedSequence X) (a : X) :
    Tendsto x atTop (𝓝 a) ↔ Tendsto (fun j : ℕ ↦ x j.succPNat) atTop (𝓝 a) := by
  change Tendsto x atTop (𝓝 a) ↔ Tendsto (x ∘ OrderIso.pnatIsoNat.symm) atTop (𝓝 a)
  rw [← tendsto_map'_iff, OrderIso.map_atTop]
abbrev OneBasedLimitByShift := @p294_l51

end Lebl.GuideToCultivatingComplexAnalysis.AppendixC
