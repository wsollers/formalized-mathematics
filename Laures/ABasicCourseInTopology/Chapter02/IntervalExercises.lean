import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set Function
open scoped unitInterval

def middleSegment (a b c d : ℝ) : Set ↥(Icc a d) := Subtype.val ⁻¹' Icc b c

theorem exercise_2_4_39 {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Nonempty (Collapse (middleSegment a b c d) ≃ₜ ↥(Icc a (b + (d - c)))) := by
  let F : ℝ → ℝ := fun t => min t b + (max t c - c)
  have hc : Continuous F :=
    (continuous_id.min continuous_const).add ((continuous_id.max continuous_const).sub continuous_const)
  have hF (x : Icc a d) : F x ∈ Icc a (b + (d - c)) := by
    have hx := x.property
    simp only [F,min_def,max_def,mem_Icc] at hx ⊢
    split_ifs <;> constructor <;> linarith
  let q : ↥(Icc a d) → ↥(Icc a (b + (d - c))) := fun x => ⟨F x,hF x⟩
  have hq : Continuous q := (hc.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective q := by
    rintro ⟨t,ht,h't⟩
    by_cases hb : t ≤ b
    · refine ⟨⟨t,ht,by linarith⟩,Subtype.ext ?_⟩
      change F t = t
      rw [show F t = min t b + (max t c - c) from rfl,min_eq_left hb,
        max_eq_right (hb.trans hbc.le)]
      simp
    · refine ⟨⟨t-b+c,by constructor <;> linarith⟩,Subtype.ext ?_⟩
      change F (t-b+c) = t
      unfold F
      rw [min_eq_right (by linarith),max_eq_left (by linarith)]
      linarith
  have hm : (middleSegment a b c d).Nonempty :=
    ⟨⟨b,hab.le,(hbc.trans hcd).le⟩,le_rfl,hbc.le⟩
  have hk (x y : Icc a d) :
      collapseMap (middleSegment a b c d) x = collapseMap _ y ↔ q x = q y := by
    rw [example_2_4_16_kernel,Subtype.ext_iff,Subtype.ext_iff]
    change (x.val = y.val ∨ (b ≤ x.val ∧ x.val ≤ c) ∧ (b ≤ y.val ∧ y.val ≤ c)) ↔
      F x.val = F y.val
    constructor
    · rintro (he|⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩)
      · rw [he]
      · simp [F,min_eq_right hx,min_eq_right hy,max_eq_right hx',max_eq_right hy']
    · intro e
      simp only [F,min_def,max_def] at e
      split_ifs at e <;> first | left; linarith | right; exact ⟨⟨by linarith,by linarith⟩,
        ⟨by linarith,by linarith⟩⟩
  obtain ⟨e,_⟩ := equalFiberHomeomorph (example_2_4_16_quotient _ hm)
    (hq.isClosedMap.isQuotientMap hq hs) hk
  exact ⟨e⟩
abbrev CollapseInteriorSegment := @exercise_2_4_39

variable {n : ℕ} (X : Set (Rn n))

def coneMap (p : ↥X × ↥I) : Rn n × ℝ := ((1 - p.2.val) • p.1.val,p.2.val)

def coneOnto : ↥X × ↥I → range (coneMap X) := rangeFactorization (coneMap X)

theorem exercise_2_4_40_image :
    range (coneMap X) = ⋃ t : I, (fun x : Rn n => ((1-t.val) • x,t.val)) '' X := by
  ext p
  constructor
  · rintro ⟨⟨x,t⟩,rfl⟩
    exact mem_iUnion.mpr ⟨t,x.val,x.property,rfl⟩
  · intro h
    obtain ⟨t,x,hx,rfl⟩ := mem_iUnion.mp h
    exact ⟨(⟨x,hx⟩,t),rfl⟩
abbrev ConeSlices := @exercise_2_4_40_image

theorem exercise_2_4_40_compact (hX : IsCompact X) : IsQuotientMap (coneOnto X) := by
  letI := isCompact_iff_compactSpace.mp hX
  have hc : Continuous (coneOnto X) := by
    have h : Continuous (coneMap X) := by unfold coneMap; fun_prop
    exact h.subtype_mk _
  exact hc.isClosedMap.isQuotientMap hc (by rintro ⟨_,p,rfl⟩; exact ⟨p,rfl⟩)
abbrev CompactBaseConeIdentification := @exercise_2_4_40_compact

theorem exercise_2_4_40_identification :
    ¬ IsQuotientMap (coneOnto ({0}ᶜ : Set (Rn 1))) := by
  let S : Set (Rn 1) := {0}ᶜ
  let u : Rn 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hnu : u ∈ S := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let U : Set (range (coneMap S)) := {z | z.val.2 = 1 ∨ (1-z.val.2)^2 < ‖z.val.1‖}
  have pre : coneOnto S ⁻¹' U = {p | 1 - p.2.val < ‖p.1.val‖} := by
    ext ⟨x,t⟩
    change (t.val = 1 ∨ (1-t.val)^2 < ‖(1-t.val) • x.val‖) ↔ 1-t.val < ‖x.val‖
    have hx := norm_pos_iff.mpr (show x.val ≠ 0 from x.property)
    rw [norm_smul_of_nonneg (sub_nonneg.mpr t.property.2),sq]
    rcases t.property.2.eq_or_lt with h|h
    · simp [h,hx]
    · rw [or_iff_right h.ne,mul_lt_mul_iff_right₀ (sub_pos.mpr h)]
  intro hq
  have ho : IsOpen U := by
    apply hq.isCoinducing.isOpen_preimage.mp
    rw [pre]
    exact isOpen_lt (continuous_const.sub continuous_snd.subtype_val) continuous_fst.subtype_val.norm
  let a := coneOnto S (⟨u,hnu⟩,1)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho a (Or.inl rfl)
  let r := min 1 (ε/2)
  have hr : 0 < r := lt_min zero_lt_one (by linarith)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hre : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have hrn : ‖r • u‖ = r := by rw [norm_smul_of_nonneg hr.le,hu,mul_one]
  let x : S := ⟨r • u,norm_ne_zero_iff.mp (hrn.trans_ne hr.ne')⟩
  let t : I := ⟨1-r,sub_nonneg.mpr hr1,sub_le_self _ hr.le⟩
  have hm : coneOnto S (x,t) ∈ Metric.ball a ε := by
    change max (dist ((1-(1-r)) • (r • u)) ((1-(1:ℝ)) • u))
      (dist (1-r) (1:ℝ)) < ε
    rw [sub_sub_cancel,sub_self,zero_smul,dist_zero_right,norm_smul_of_nonneg hr.le,hrn,
      Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr.le]
    exact max_lt ((mul_le_of_le_one_left hr.le hr1).trans_lt hre) hre
  have bad : (x,t) ∈ coneOnto S ⁻¹' U := hball hm
  rw [pre] at bad
  change 1 - (1 - r) < ‖r • u‖ at bad
  rw [sub_sub_cancel,hrn] at bad
  exact lt_irrefl _ bad
abbrev PuncturedConeNotIdentification := exercise_2_4_40_identification

end Laures.ABasicCourseInTopology.Chapter02
