import Laures.ABasicCourseInTopology.Chapter02.Identifications
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Set Topology TopologicalSpace Projectivization NormedSpace

section Lines
variable (K : Type*) [Field K] (E : Type*) [AddCommGroup E] [Module K E] [TopologicalSpace E]

def lineTopology : TopologicalSpace (Projectivization K E) :=
  coinduced (mk' K : {x : E // x ≠ 0} → Projectivization K E) inferInstance

theorem lineProjection :
    letI := lineTopology K E
    IsQuotientMap (mk' K : {x : E // x ≠ 0} → Projectivization K E) := by
  letI := lineTopology K E
  exact ⟨⟨rfl⟩,fun l => ⟨⟨l.rep,l.rep_nonzero⟩,mk_rep l⟩⟩
end Lines

abbrev example_2_4_2_real (n : ℕ) := Projectivization ℝ (Rn (n+1))
abbrev RealProjective := example_2_4_2_real
abbrev example_2_4_2_complex (n : ℕ) := Projectivization ℂ (EuclideanSpace ℂ (Fin (n+1)))
abbrev ComplexProjective := example_2_4_2_complex

instance (n : ℕ) : TopologicalSpace (RealProjective n) := lineTopology ℝ _
instance (n : ℕ) : TopologicalSpace (ComplexProjective n) := lineTopology ℂ _

private theorem sphere_ne {n : ℕ} (x : UnitSphere n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((show ‖x.val‖ = 1 from x.property).trans_ne one_ne_zero)

def sphereLine (n : ℕ) (x : UnitSphere n) : RealProjective n :=
  mk ℝ x.val (sphere_ne x)

theorem example_2_4_12 (n : ℕ) :
    IsOpenMap (sphereLine n) ∧ IsQuotientMap (sphereLine n) := by
  let E := Rn (n+1)
  let P := {x : E // x ≠ 0}
  let π : P → RealProjective n := mk' ℝ
  have hπ : IsQuotientMap π := lineProjection ℝ E
  let N : P → UnitSphere n := fun x => ⟨normalize x.val,norm_normalize x.property⟩
  let D : P → UnitSphere n := fun x => ⟨-normalize x.val,by
    change ‖-normalize x.val‖ = 1
    rw [norm_neg,norm_normalize x.property]⟩
  have hN : Continuous N :=
    ((continuous_subtype_val.norm.inv₀ (fun x : P => norm_ne_zero_iff.mpr x.property)).smul
      continuous_subtype_val).subtype_mk _
  have hD : Continuous D := hN.subtype_val.neg.subtype_mk _
  have lineN (x : P) : sphereLine n (N x) = π x :=
    (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖x.val‖⁻¹,rfl⟩
  have lineD (x : P) : sphereLine n (D x) = π x :=
    (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-(‖x.val‖⁻¹),neg_smul _ _⟩
  have ho : IsOpenMap (sphereLine n) := by
    intro U hU
    have he : π ⁻¹' (sphereLine n '' U) = N ⁻¹' U ∪ D ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h.symm
        have hy' := normalize_eq_self_of_norm_eq_one (show ‖y.val‖ = 1 from y.property)
        rcases lt_trichotomy a 0 with hn|hz|hp
        · have e : D x = y := Subtype.ext (by
            change -normalize x.val = y.val
            rw [← ha,normalize_smul_of_neg hn,hy',neg_neg])
          exact Or.inr (show D x ∈ U by rwa [e])
        · exact (x.property (ha.symm.trans (by simp [hz]))).elim
        · have e : N x = y := Subtype.ext (by
            change normalize x.val = y.val
            rw [← ha,normalize_smul_of_pos hp,hy'])
          exact Or.inl (show N x ∈ U by rwa [e])
      · rintro (h|h)
        · exact ⟨N x,h,lineN x⟩
        · exact ⟨D x,h,lineD x⟩
    apply hπ.isCoinducing.isOpen_preimage.mp
    rw [he]
    exact (hU.preimage hN).union (hU.preimage hD)
  have hc : Continuous (sphereLine n) :=
    hπ.continuous.comp (continuous_subtype_val.subtype_mk sphere_ne)
  refine ⟨ho,ho.isQuotientMap hc ?_⟩
  intro l
  obtain ⟨x,rfl⟩ := hπ.surjective l
  exact ⟨N x,lineN x⟩
abbrev SphereToLinesIsOpen := example_2_4_12

end Laures.ABasicCourseInTopology.Chapter02
