import Laures.ABasicCourseInTopology.Chapter07.ProjectiveCells
import Laures.ABasicCourseInTopology.Chapter07.Mobius
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.LocalAtTarget

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set Topology Projectivization NormedSpace Submodule
open scoped InnerProductSpace

namespace Strip
abbrev S := ↥(UnitSphere 1)
abbrev E := Rn 2
abbrev Lines := RealProjective 2
abbrev Bundle := {p : RealProjective 1 × E // p.2 ∈ p.1.submodule}

def encode (u : E) (s : ℝ) (h : (u,s) ≠ (0,0)) : Lines :=
  Projectivization.mk ℝ (splitFrame 2 (u,s))
    (fun e => h ((splitFrame 2).injective (e.trans (map_zero _).symm)))

lemma equal {u v : E} {s t : ℝ} {h k} :
    encode u s h = encode v t k ↔ ∃ a : ℝ, a • v = u ∧ a*t = s := by
  unfold encode
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a,e⟩
    rw [← map_smul] at e
    exact ⟨a,Prod.mk.inj ((splitFrame 2).injective e)⟩
  rintro ⟨a,l,r⟩
  exact ⟨a,(map_smul _ _ _).symm.trans (congrArg (splitFrame 2) (Prod.ext l r))⟩

lemma encodeContinuous {T : Type} [TopologicalSpace T] {u : T → E} {s : T → ℝ}
    (hu : Continuous u) (hs : Continuous s) (h : ∀ x, (u x,s x) ≠ (0,0)) :
    Continuous fun x => encode (u x) (s x) (h x) :=
  (lineProjection ℝ (Rn 3)).continuous.comp
    (((splitFrame 2).continuous.comp (hu.prodMk hs)).subtype_mk fun x e =>
      h x ((splitFrame 2).injective (e.trans (map_zero _).symm)))

def hole := encode 0 1 (by simp)
abbrev Chart := {l : Lines // l ≠ hole}
lemma nz (u : S) : u.val ≠ 0 := norm_ne_zero_iff.mp ((show ‖u.val‖ = 1 from u.property).trans_ne one_ne_zero)

def P (z : S × ℝ) : Chart :=
  ⟨encode z.1.val z.2 (fun e => nz z.1 (congrArg Prod.fst e)),by
    intro e
    obtain ⟨a,l,_⟩ := equal.mp e
    exact nz z.1 (l.symm.trans (smul_zero _))⟩

def B (z : S × ℝ) : Bundle :=
  ⟨(sphereLine 1 z.1,z.2 • z.1.val),by
    rw [sphereLine,submodule_mk]
    exact Submodule.mem_span_singleton.mpr ⟨z.2,rfl⟩⟩

theorem quotientB : IsQuotientMap B := by
  let A : Set (RealProjective 1 × E) := {p | p.2 ∈ p.1.submodule}
  let q := Prod.map (sphereLine 1) (id : E → E)
  have openq : IsOpenMap q := (example_2_4_12 1).1.prodMap IsOpenMap.id
  have hq : IsQuotientMap (A.restrictPreimage q) :=
    (openq.restrictPreimage A).isQuotientMap
      ((((example_2_4_12 1).2.continuous.prodMap continuous_id).comp
        continuous_subtype_val).subtype_mk _)
      (((example_2_4_12 1).2.surjective.prodMap Function.bijective_id.surjective).restrictPreimage A)
  let f (z : ↥(q ⁻¹' A)) := (z.val.1,⟪z.val.1.val,z.val.2⟫_ℝ)
  have e : B ∘ f = A.restrictPreimage q := by
    funext z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have h : z.val.2 ∈ (sphereLine 1 z.val.1).submodule := z.property
    rw [sphereLine,submodule_mk,Submodule.mem_span_singleton] at h
    obtain ⟨a,ha⟩ := h
    change ⟪z.val.1.val,z.val.2⟫_ℝ • z.val.1.val = z.val.2
    rw [← ha,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show ‖z.val.1.val‖ = 1 from z.val.1.property,one_pow,mul_one]
  exact IsQuotientMap.of_comp (show Continuous f by unfold f; fun_prop)
    ((((example_2_4_12 1).2.continuous.comp continuous_fst).prodMk
      (continuous_snd.smul continuous_fst.subtype_val)).subtype_mk _)
    (by rw [e]; exact hq)

theorem quotientP : IsQuotientMap P := by
  letI := Chapter03.exercise_3_2_62_real 2
  let q : {w : Rn 3 // w ≠ 0} → Lines := mk' ℝ
  let D := q ⁻¹' ({hole}ᶜ : Set Lines)
  let u (z : D) := ((splitFrame 2).symm z.val.val).1
  let s (z : D) := ((splitFrame 2).symm z.val.val).2
  have e (z : D) : splitFrame 2 (u z,s z) = z.val.val := (splitFrame 2).apply_symm_apply _
  have ne (z : D) : u z ≠ 0 := by
    intro h
    apply z.property
    apply (mk_eq_mk_iff' ℝ _ _ _ _).mpr
    refine ⟨s z,?_⟩
    change s z • splitFrame 2 (0,1) = z.val.val
    rw [← map_smul,← e z,h]
    simp
  let f (z : D) : S × ℝ :=
    (⟨normalize (u z),norm_normalize (ne z)⟩,‖u z‖⁻¹ * s z)
  have cf : Continuous f := by
    have c : Continuous u := by unfold u; fun_prop
    have d := c.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (ne z))
    exact ((d.smul c).subtype_mk _).prodMk (d.mul (show Continuous s by unfold s; fun_prop))
  have cp : Continuous P :=
    (encodeContinuous continuous_fst.subtype_val continuous_snd
      (fun z h => nz z.1 (congrArg Prod.fst h))).subtype_mk _
  apply IsQuotientMap.of_comp cf cp
  have he : P ∘ f = ({hole}ᶜ : Set Lines).restrictPreimage q := by
    funext z
    apply Subtype.ext
    apply (mk_eq_mk_iff' ℝ _ _ _ _).mpr
    refine ⟨‖u z‖⁻¹,?_⟩
    change ‖u z‖⁻¹ • z.val.val = splitFrame 2 (normalize (u z),‖u z‖⁻¹ * s z)
    rw [← e z,← map_smul]
    rfl
  rw [he]
  exact (lineProjection ℝ (Rn 3)).restrictPreimage_isOpen isClosed_singleton.isOpen_compl

lemma fibers (x y : S × ℝ) : B x = B y ↔ P x = P y := by
  rw [Subtype.ext_iff,Subtype.ext_iff,Prod.ext_iff]
  change (sphereLine 1 x.1 = sphereLine 1 y.1 ∧ x.2 • x.1.val = y.2 • y.1.val) ↔
    encode x.1.val x.2 (fun e => nz x.1 (congrArg Prod.fst e)) =
      encode y.1.val y.2 (fun e => nz y.1 (congrArg Prod.fst e))
  simp only [sphereLine,mk_eq_mk_iff',equal]
  have sq (a : ℝ) (h : a • y.1.val = x.1.val) : a*a = 1 := by
    have n : |a| = 1 := by
      simpa [norm_smul,Real.norm_eq_abs,show ‖x.1.val‖ = 1 from x.1.property,
        show ‖y.1.val‖ = 1 from y.1.property] using congrArg norm h
    rw [← pow_two,← sq_abs,n,one_pow]
  constructor
  · rintro ⟨⟨a,h⟩,k⟩
    rw [← h,smul_smul] at k
    have m : x.2*a = y.2 := smul_left_injective ℝ (nz y.1) k
    exact ⟨a,h,by rw [← m,mul_comm a, mul_assoc,sq a h,mul_one]⟩
  rintro ⟨a,h,k⟩
  exact ⟨⟨a,h⟩,by rw [← k,← h,smul_smul,mul_comm a y.2,mul_assoc,sq a h,mul_one]⟩

def chart := (equalFiberHomeomorph quotientB quotientP fibers).choose
lemma chart_apply (z : S × ℝ) : chart (B z) = P z :=
  (equalFiberHomeomorph quotientB quotientP fibers).choose_spec z

private lemma move (x y : Lines) : ∃ e : Lines ≃ₜ Lines, e x = y := by
  obtain ⟨u,rfl⟩ := (example_2_4_12 2).2.surjective x
  obtain ⟨v,rfl⟩ := (example_2_4_12 2).2.surjective y
  let r := Submodule.reflection (ℝ ∙ (u.val - v.val))ᗮ
  let h : ↥(UnitSphere 2) ≃ₜ ↥(UnitSphere 2) :=
    r.toHomeomorph.subtype fun z => by
      change ‖z‖ = 1 ↔ ‖r z‖ = 1
      rw [r.norm_map]
  have w : h u = v := Subtype.ext (Submodule.reflection_sub
    ((show ‖u.val‖ = 1 from u.property).trans (show ‖v.val‖ = 1 from v.property).symm))
  obtain ⟨e,he⟩ := equalFiberHomeomorph (example_2_4_12 2).2
    ((example_2_4_12 2).2.comp h.isQuotientMap) (by
      intro a b
      simp only [Function.comp_apply,sphereLine,mk_eq_mk_iff']
      change (∃ t : ℝ, t • b.val = a.val) ↔ ∃ t : ℝ, t • r b.val = r a.val
      simp only [← map_smul,r.injective.eq_iff])
  exact ⟨e,(he u).trans (congrArg (sphereLine 2) w)⟩

end Strip

open Strip in
theorem exercise_7_3_122_puncture (x : RealProjective 2) :
    Nonempty ({l : RealProjective 2 // l ≠ x} ≃ₜ Strip.Bundle) := by
  obtain ⟨e,he⟩ := Strip.move x hole
  let h : {l : Lines // l ≠ x} ≃ₜ Chart := e.subtype fun l => by
    change l ≠ x ↔ e l ≠ hole
    rw [← he]
    exact (not_congr e.injective.eq_iff).symm
  exact ⟨h.trans Strip.chart.symm⟩
abbrev PuncturedPlaneBundle := exercise_7_3_122_puncture

end Laures.ABasicCourseInTopology.Chapter07
