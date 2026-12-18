import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Data.Set.Restrict
import Mathlib.Topology.Algebra.Support

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixA
open Set

abbrev p203_l03 := Complex.I_sq
abbrev ImaginaryUnitSquare := p203_l03

theorem p203_l04 (n : ℕ) :
    (∃ k : Chapter00.PositiveIndex, (k : ℕ) = n) ↔ 1 ≤ n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact PNat.pos k
  · exact fun h => ⟨⟨n, h⟩, rfl⟩
abbrev PositiveDimensionIndices := p203_l04

abbrev p203_l07 := @Set.mem_sdiff
abbrev DifferenceMembership := @p203_l07

abbrev p203_l09 (S : Set ℂ) : Sᶜ = univ \ S := Set.compl_eq_univ_sdiff S
abbrev PlaneComplement := p203_l09

variable {X Y : Type*}

abbrev p203_l10 [TopologicalSpace X] (S : Set X) := Chapter01.p033_l12 S
abbrev CompactClosureInDomain := @p203_l10

abbrev p203_l12 := @Set.mem_image
abbrev DirectImageMembership := @p203_l12

abbrev p203_l13 := @Set.mem_preimage
abbrev InverseImageMembership := @p203_l13

abbrev p203_l14 (f : X → Y) (hf : Function.Bijective f) : Y → X :=
  (Equiv.ofBijective f hf).symm
abbrev InverseOfBijection := @p203_l14

abbrev p203_l15 (f : X → Y) (q : Y) (x : X) : x ∈ f ⁻¹' {q} ↔ f x = q :=
  Set.mem_singleton_iff (a := f x) (b := q)
abbrev FiberMembership := @p203_l15

theorem p203_l16 (f : X → Y) (hf : Function.Bijective f) (q : Y) :
    f ⁻¹' {q} = {p203_l14 f hf q} := by
  apply Set.ext
  intro x
  rw [p203_l15, Set.mem_singleton_iff]
  exact (Equiv.ofBijective f hf).apply_eq_iff_eq_symm_apply
abbrev FiberOfBijection := @p203_l16

abbrev p203_l19 := @Set.restrict_apply
abbrev RestrictionValue := @p203_l19

theorem p203_l20 [TopologicalSpace X] {U : Set X} (f : U → ℂ) :
    tsupport f = closure {p : U | f p ≠ 0} ∧
    (HasCompactSupport f ↔ p203_l10 {p : U | f p ≠ 0}) :=
  ⟨rfl, hasCompactSupport_def (f := f)⟩
abbrev CompactSupportInDomain := @p203_l20

abbrev p203_l21 := @funext_iff
abbrev IdenticalFunctions := @p203_l21

abbrev p203_l22 := @Function.comp_apply
abbrev CompositionValue := @p203_l22

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixA
