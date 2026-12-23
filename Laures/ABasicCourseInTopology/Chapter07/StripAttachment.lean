import Laures.ABasicCourseInTopology.Chapter07.PuncturedPlane

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set Topology

namespace Strip
abbrev Band := LineDiskBundle
abbrev Filling := Pushout stripBoundary boundaryIn

def incl : C(Band,Bundle) :=
  ⟨fun x => ⟨(x.val.1,euclid x.val.2.val),x.property⟩,by fun_prop⟩

lemma incl_inj : Function.Injective incl := by
  intro x y e
  have sameLine : x.val.1 = y.val.1 := congrArg (fun point : Bundle => point.val.1) e
  have sameVector : euclid x.val.2.val = euclid y.val.2.val :=
    congrArg (fun point : Bundle => point.val.2) e
  exact Subtype.ext (Prod.ext sameLine (Subtype.ext (euclid.injective sameVector)))

abbrev J := ↥(Metric.closedBall (0 : ℝ) 1)

def toBand (z : S × J) : Band :=
  ⟨(sphereLine 1 z.1,⟨euclid.symm (z.2.val • z.1.val),by
    rw [mem_closedBall_zero_iff,euclid.symm.norm_map,norm_smul,
      show ‖z.1.val‖ = 1 from z.1.property,mul_one]
    exact mem_closedBall_zero_iff.mp z.2.property⟩),by
    change euclid (euclid.symm (z.2.val • z.1.val)) ∈ (sphereLine 1 z.1).submodule
    rw [euclid.apply_symm_apply]
    exact (B (z.1,z.2.val)).property⟩

lemma incl_toBand (z : S × J) : incl (toBand z) = B (z.1,z.2.val) :=
  Subtype.ext (Prod.ext rfl (euclid.apply_symm_apply _))

lemma band_onto : Function.Surjective toBand := by
  intro x
  obtain ⟨⟨u,t⟩,h⟩ := quotientB.surjective (incl x)
  have k : t • u.val = euclid x.val.2.val := congrArg (fun z : Bundle => z.val.2) h
  have ht : t ∈ Metric.closedBall (0 : ℝ) 1 := by
    have m : ‖euclid x.val.2.val‖ ≤ 1 := by
      rw [euclid.norm_map]
      exact mem_closedBall_zero_iff.mp x.val.2.property
    rw [← k,norm_smul,show ‖u.val‖ = 1 from u.property,mul_one] at m
    exact mem_closedBall_zero_iff.mpr m
  exact ⟨(u,⟨t,ht⟩),incl_inj ((incl_toBand _).trans h)⟩

def band : C(Band,Lines) :=
  ⟨fun x => (chart (incl x)).val,(chart.continuous.comp incl.continuous).subtype_val⟩

lemma band_apply (z : S × J) : band (toBand z) = (P (z.1,z.2.val)).val := by
  change (chart (incl (toBand z))).val = _
  rw [incl_toBand,chart_apply]

def fill : C(PlaneDisk,Lines) :=
  ⟨fun y => encode (euclid y.val) 1 (by simp),
    encodeContinuous (euclid.continuous.comp continuous_subtype_val) continuous_const (by simp)⟩

lemma seam : band ∘ stripBoundary = fill ∘ boundaryIn := by
  funext z
  have e : incl (stripBoundary z) = B (toRound z,1) :=
    Subtype.ext (Prod.ext rfl (one_smul ℝ _).symm)
  change (chart (incl (stripBoundary z))).val = _
  rw [e,chart_apply]
  rfl

lemma fill_inj : Function.Injective fill := by
  intro x y h
  change encode (euclid x.val) 1 (by simp) = encode (euclid y.val) 1 (by simp) at h
  obtain ⟨a,l,r⟩ := equal.mp h
  rw [mul_one] at r
  rw [r,one_smul] at l
  exact Subtype.ext (euclid.injective l.symm)

lemma common {x : Band} {y : PlaneDisk} (h : band x = fill y) :
    pushLeft stripBoundary boundaryIn x = pushRight stripBoundary boundaryIn y := by
  obtain ⟨z,rfl⟩ := band_onto x
  rw [band_apply] at h
  change encode z.1.val z.2.val (fun equality => nz z.1 (congrArg Prod.fst equality)) =
    encode (euclid y.val) 1 (by simp) at h
  obtain ⟨a,l,r⟩ := equal.mp h
  have m : ‖a‖ ≤ 1 := by
    rw [mul_one] at r
    rw [r]
    exact mem_closedBall_zero_iff.mp z.2.property
  have n : ‖y.val‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
  have k := congrArg norm l
  rw [norm_smul,euclid.norm_map,show ‖z.1.val‖ = 1 from z.1.property] at k
  have b : ‖y.val‖ = 1 := le_antisymm n (by nlinarith [norm_nonneg y.val])
  let p : Circle := ⟨y.val,mem_sphere_zero_iff_norm.mpr b⟩
  have e : toBand z = stripBoundary p :=
    incl_inj (chart.injective (Subtype.ext
      ((band_apply z).trans (h.trans (congrFun seam p).symm))))
  rw [e]
  exact pushCommutes stripBoundary boundaryIn p

def glued : C(Filling,Lines) := pushDesc stripBoundary boundaryIn band fill seam

lemma injective : Function.Injective glued := by
  intro x y
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      cases x <;> cases y <;> intro h
      · exact congrArg (pushLeft stripBoundary boundaryIn)
          (incl_inj (chart.injective (Subtype.ext h)))
      · exact common h
      · exact (common h.symm).symm
      · exact congrArg (pushRight stripBoundary boundaryIn) (fill_inj h)

lemma surjective : Function.Surjective glued := by
  intro l
  by_cases h : l = hole
  · exact ⟨pushRight stripBoundary boundaryIn ⟨0,by simp⟩,by
      rw [h]
      change encode (euclid 0) 1 (by simp) = encode 0 1 (by simp)
      exact equal.mpr ⟨1,by rw [one_smul,map_zero],one_mul _⟩⟩
  obtain ⟨⟨u,t⟩,e⟩ := quotientP.surjective ⟨l,h⟩
  have k : (P (u,t)).val = l := congrArg Subtype.val e
  by_cases ht : ‖t‖ ≤ 1
  · exact ⟨pushLeft stripBoundary boundaryIn (toBand (u,⟨t,mem_closedBall_zero_iff.mpr ht⟩)),
      (band_apply _).trans k⟩
  have hp : 1 < ‖t‖ := not_le.mp ht
  let y : PlaneDisk := ⟨euclid.symm (t⁻¹ • u.val),by
    rw [mem_closedBall_zero_iff,euclid.symm.norm_map,norm_smul,
      show ‖u.val‖ = 1 from u.property,mul_one,norm_inv]
    exact inv_le_one_of_one_le₀ hp.le⟩
  refine ⟨pushRight stripBoundary boundaryIn y,Eq.trans ?_ k⟩
  change encode (euclid y.val) 1 (by simp) =
    encode u.val t (fun equality => nz u (congrArg Prod.fst equality))
  exact equal.mpr ⟨t⁻¹,(euclid.apply_symm_apply _).symm,
    inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans hp))⟩

end Strip

open Strip in
theorem exercise_7_3_122_attach :
    ∃ e : Pushout stripBoundary boundaryIn ≃ₜ RealProjective 2,
      (∀ x, e (pushLeft stripBoundary boundaryIn x) = band x) ∧
      (∀ y, e (pushRight stripBoundary boundaryIn y) = fill y) := by
  letI : CompactSpace Strip.S := isCompact_iff_compactSpace.mp (by
    rw [show UnitSphere 1 = Rim 2 by ext; simp [UnitSphere,p032_l11,Rim,Metric.mem_sphere]]
    exact isCompact_sphere _ _)
  letI : CompactSpace Band := band_onto.compactSpace (show Continuous toBand by
    apply Continuous.subtype_mk
    exact (((example_2_4_12 1).2.continuous.comp continuous_fst).prodMk
      ((euclid.symm.continuous.comp (continuous_snd.subtype_val.smul
        continuous_fst.subtype_val)).subtype_mk _)))
  letI := Chapter03.exercise_3_2_62_real 2
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr
    ⟨glued.continuous,Strip.injective,Strip.surjective⟩).homeomorph glued,fun _ => rfl,fun _ => rfl⟩
abbrev FillStripBoundary := exercise_7_3_122_attach

end Laures.ABasicCourseInTopology.Chapter07
