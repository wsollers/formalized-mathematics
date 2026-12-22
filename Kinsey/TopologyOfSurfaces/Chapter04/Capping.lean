import Kinsey.TopologyOfSurfaces.Chapter04.Projective

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc

def halfDisc (z : D) : D := ⟨z.val / 2,by
  have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  rw [mem_closedBall,dist_zero_right,norm_div]
  norm_num
  linarith⟩

lemma half_norm (z : D) : ‖(halfDisc z).val‖ = ‖z.val‖ / 2 := by
  simp [halfDisc,norm_div]

def filling (z : D) := project (halfDisc z)

lemma fill_inj : Injective filling := by
  intro x y h
  have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  rcases (figure_4_29.1 _ _).mp h with e | ⟨he,_⟩
  · apply Subtype.ext
    have e' : x.val / 2 = y.val / 2 := congrArg Subtype.val e
    exact (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp e'
  · rw [half_norm] at he
    linarith

lemma fill_cont : Continuous filling := project_cont.comp (by unfold halfDisc; fun_prop)

lemma fill_seam {f : MobiusBand → ProjectivePlane}
    (e : ∀ p, f (band p) = radial (outer p)) (z : D) (x : MobiusBand) :
    filling z = f x ↔ ∃ i, z = Chapter01.rim i ∧ x = freeEdge i := by
  have seam (i : Circle) : filling (Chapter01.rim i) = f (freeEdge i) := by
    rw [freeEdge,e]
    apply congrArg project
    apply Subtype.ext
    simp [halfDisc,Chapter01.rim,polar,outer]
    <;> ring
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := band_surj x
    rw [e] at h
    have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have eq : halfDisc z = polar (outer p) := by
      rcases (figure_4_29.1 _ _).mp h with he | ⟨he,_⟩
      · exact he
      · rw [half_norm] at he
        linarith
    have hn := half_norm z
    rw [eq,polar_norm] at hn
    change (1+p.2.val)/2 = ‖z.val‖/2 at hn
    have hp : p.2 = 0 := Subtype.ext (show p.2.val = 0 by linarith [p.2.property.1])
    refine ⟨p.1,fill_inj ?_,congrArg band (Prod.ext rfl hp)⟩
    rw [seam,freeEdge,← show p = (p.1,0) from Prod.ext rfl hp,e]
    exact h
  · rintro ⟨i,rfl,rfl⟩
    exact seam i

lemma cap_cover {f : MobiusBand → ProjectivePlane}
    (e : ∀ p, f (band p) = radial (outer p)) :
    Surjective (Sum.elim filling f) := by
  intro x
  obtain ⟨z,rfl⟩ := (show Surjective project from rangeFactorization_surjective) x
  obtain ⟨p,rfl⟩ := polar_surj z
  rcases le_total p.2.val (1/2) with h | h
  · let w : D := ⟨2*(polar p).val,by
      rw [mem_closedBall,dist_zero_right,norm_mul,polar_norm]
      norm_num
      linarith⟩
    refine ⟨.inl w,congrArg project (Subtype.ext ?_)⟩
    change 2 * (polar p).val / 2 = (polar p).val
    ring
  · let t : unitInterval := ⟨2*p.2.val-1,by constructor <;> linarith [p.2.property.2]⟩
    refine ⟨.inr (band (p.1,t)),(e _).trans (congrArg radial ?_)⟩
    exact Prod.ext rfl (Subtype.ext (show (1+(2*p.2.val-1))/2 = p.2.val by ring))

theorem exercise_4_20_band :
    ∃ p : Patch ProjectivePlane, Nonempty (MobiusBand ≃ₜ p.rest) := by
  obtain ⟨f,hf,e⟩ := p077_l08
  haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
  have comp : filling '' {z | ‖z.val‖ < 1} = (range f)ᶜ := by
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩ ⟨x,hx⟩
      obtain ⟨i,rfl,_⟩ := (fill_seam e _ _).mp hx.symm
      simpa [Chapter01.rim,Circle.norm_coe] using hz
    · intro h
      obtain ⟨z | x,rfl⟩ := cap_cover e u
      · refine ⟨z,?_,rfl⟩
        have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
        refine lt_of_le_of_ne hz fun he => ?_
        let i : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr he⟩
        exact h ⟨freeEdge i,((fill_seam e z _).mpr ⟨i,rfl,rfl⟩).symm⟩
      · exact (h ⟨x,rfl⟩).elim
  let p : Patch ProjectivePlane :=
    ⟨filling,(fill_cont.isClosedEmbedding fill_inj).isEmbedding,
      comp.symm ▸ (isCompact_range hf.continuous).isClosed.isOpen_compl⟩
  have he : range f = p.coreᶜ := by
    change range f = (filling '' {z | ‖z.val‖ < 1})ᶜ
    rw [comp,compl_compl]
  exact ⟨p,⟨hf.toHomeomorph.trans (Homeomorph.setCongr he)⟩⟩
abbrev MobiusIsPuncturedProjectivePlane := exercise_4_20_band

end
end Kinsey.TopologyOfSurfaces.Chapter04
