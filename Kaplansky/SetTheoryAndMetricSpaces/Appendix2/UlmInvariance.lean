import Kaplansky.SetTheoryAndMetricSpaces.Appendix2.UlmBasics
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u
/-- Additive isomorphisms preserve all transfinite Ulm invariants. -/
theorem ulmInvariant_iso (p : ℕ) {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Fact p.Prime] (e : G ≃+ H) (α : Ordinal.{u}) :
    ulmInvariant p G α = ulmInvariant p H α := by
  have filtration (α : Ordinal.{u}) (x : G) :
      e x ∈ ulmFiltration p H α ↔ x ∈ ulmFiltration p G α := by
    induction α using SuccOrder.limitRecOn generalizing x with
    | isMin a ha =>
      obtain rfl := ha.eq_bot
      simp only [ulmFiltration, transfiniteIterate_bot]
      trivial
    | succ a ha ih =>
      simp only [ulmFiltration, transfiniteIterate_succ _ _ _ ha]
      change e x ∈ (ulmFiltration p H a).map (p • AddMonoidHom.id H) ↔
        x ∈ (ulmFiltration p G a).map (p • AddMonoidHom.id G)
      constructor
      · rintro ⟨y, hy, heq⟩
        refine ⟨e.symm y, (ih (e.symm y)).mp (by simpa using hy), ?_⟩
        apply e.injective
        simpa using heq
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e y, (ih y).mpr hy, by simp⟩
    | isSuccLimit a ha ih =>
      simp only [ulmFiltration, transfiniteIterate_limit _ _ _ ha]
      change e x ∈ (⨅ b : Set.Iio a, ulmFiltration p H b.val) ↔
        x ∈ (⨅ b : Set.Iio a, ulmFiltration p G b.val)
      simp only [AddSubgroup.mem_iInf]
      exact forall_congr' fun b => ih b.val b.property x
  have torsion (x : G) : e x ∈ pTorsionSubgroup p H ↔ x ∈ pTorsionSubgroup p G := by
    change p • e x = 0 ↔ p • x = 0
    rw [← map_nsmul, e.map_eq_zero_iff]
  let A := pTorsionSubgroup p G ⊓ ulmFiltration p G α
  let A' := pTorsionSubgroup p H ⊓ ulmFiltration p H α
  let B := (pTorsionSubgroup p G ⊓ ulmFiltration p G (α+1)).comap A.subtype
  let B' := (pTorsionSubgroup p H ⊓ ulmFiltration p H (α+1)).comap A'.subtype
  have memA (x : G) : e x ∈ A' ↔ x ∈ A := and_congr (torsion x) (filtration α x)
  let ae : A ≃+ A' :=
    { toFun := fun x => ⟨e x.val, (memA x.val).mpr x.property⟩
      invFun := fun y => ⟨e.symm y.val, (memA (e.symm y.val)).mp (by simpa only [e.apply_symm_apply] using y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val) }
  have hB : B.map ae.toAddMonoidHom = B' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e x.val ∈ pTorsionSubgroup p H ∧ e x.val ∈ ulmFiltration p H (α+1)
      exact ⟨(torsion x.val).mpr hx.1, (filtration (α+1) x.val).mpr hx.2⟩
    · intro hy
      refine ⟨ae.symm y, ?_, ae.apply_symm_apply y⟩
      change e.symm y.val ∈ pTorsionSubgroup p G ∧ e.symm y.val ∈ ulmFiltration p G (α+1)
      exact ⟨(torsion (e.symm y.val)).mp (by simpa using hy.1),
        (filtration (α+1) (e.symm y.val)).mp (by simpa using hy.2)⟩
  let qe := QuotientAddGroup.congr B B' ae hB
  letI := QuotientAddGroup.zmodModule (n := p) (H := B) (by
    intro x
    have hx : p • x = (0 : A) := Subtype.ext x.property.1
    rw [hx]
    exact B.zero_mem)
  letI := QuotientAddGroup.zmodModule (n := p) (H := B') (by
    intro x
    have hx : p • x = (0 : A') := Subtype.ext x.property.1
    rw [hx]
    exact B'.zero_mem)
  let le : (A ⧸ B) ≃ₗ[ZMod p] (A' ⧸ B') :=
    LinearEquiv.ofBijective (qe.toAddMonoidHom.toZModLinearMap p) qe.bijective
  exact le.rank_eq
abbrev UlmInvariantIso := @ulmInvariant_iso

end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
