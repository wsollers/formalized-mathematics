import Wilansky.TopologyForAnalysis.Chapter06.Gluing
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homeomorph.Quotient

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Metric

private abbrev rectangleBody := Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1

private theorem oddRectangleChart :
    ∃ chart : (ℝ × ℝ) ≃ₜ ℂ, rectangleBody = chart ⁻¹' Disk ∧
      ∀ point, chart (-point) = -chart point := by
  let coordinates := Complex.equivRealProdCLM.toHomeomorph
  let body := coordinates ⁻¹' rectangleBody
  have compact : IsCompact body := coordinates.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)
  have convex : Convex ℝ body :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap
  have centered : body ∈ 𝓝 0 := by
    rw [← mem_interior_iff_mem_nhds,show body = coordinates ⁻¹' rectangleBody from rfl,
      ← coordinates.preimage_interior,rectangleBody,interior_prod_eq,interior_Icc,interior_Icc]
    change ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 1
    norm_num
  have bounded := NormedSpace.isVonNBounded_of_isBounded ℝ compact.isBounded
  have roundConvex : Convex ℝ Disk := convex_closedBall _ _
  have roundCentered : Disk ∈ 𝓝 0 := closedBall_mem_nhds _ zero_lt_one
  have roundBounded := NormedSpace.isVonNBounded_closedBall ℝ ℂ 1
  let radial := gaugeRescaleHomeomorph body Disk convex centered bounded
    roundConvex roundCentered roundBounded
  have onto : radial '' body = Disk := by
    have mapped : radial '' closure body = closure Disk :=
      image_gaugeRescaleHomeomorph_closure convex centered bounded
        roundConvex roundCentered roundBounded
    rwa [compact.isClosed.closure_eq,show closure Disk = Disk from isClosed_closedBall.closure_eq]
      at mapped
  have symmetric : ∀ z ∈ body, -z ∈ body := by
    intro z member
    change Complex.equivRealProdCLM (-z) ∈ rectangleBody
    rw [map_neg]
    change Complex.equivRealProdCLM z ∈ rectangleBody at member
    obtain ⟨⟨left,right⟩,⟨bottom,top⟩⟩ := member
    exact ⟨⟨neg_le_neg right,neg_le.mp left⟩,⟨neg_le_neg top,neg_le.mp bottom⟩⟩
  have roundSymmetric : ∀ z ∈ Disk, -z ∈ Disk := by
    intro z member
    simpa [Disk,mem_closedBall] using member
  refine ⟨coordinates.symm.trans radial,?_,?_⟩
  · change rectangleBody = coordinates.symm ⁻¹' (radial ⁻¹' Disk)
    rw [← onto,radial.preimage_image,coordinates.preimage_symm]
    exact (coordinates.image_preimage rectangleBody).symm
  intro point
  change gaugeRescale body Disk (Complex.equivRealProdCLM.symm (-point)) =
    -gaugeRescale body Disk (Complex.equivRealProdCLM.symm point)
  simp only [map_neg,gaugeRescale_def,gauge_neg symmetric,gauge_neg roundSymmetric,smul_neg]

private def projectiveSeam (a b : Strip) := seam true a b ∨ rim true a b

private theorem projectivePairs (a b : Strip) :
    (projectiveSeam a b ∨ projectiveSeam b a) ↔
      (a.1.val,a.2.val) ∉ interior rectangleBody ∧
      (b.1.val,b.2.val) = -(a.1.val,a.2.val) := by
  rw [rectangleBody,interior_prod_eq,interior_Icc,interior_Icc]
  change _ ↔ ¬ ((-3 < a.1.val ∧ a.1.val < 3) ∧ (-1 < a.2.val ∧ a.2.val < 1)) ∧
    (b.1.val,b.2.val) = (-a.1.val,-a.2.val)
  simp only [projectiveSeam,seam,rim,↓reduceIte,Prod.mk.injEq]
  have ⟨left,right⟩ := a.1.property
  have ⟨bottom,top⟩ := a.2.property
  constructor
  · rintro ((⟨side,opposite,same⟩ | ⟨edge,opposite,same⟩) |
        (⟨side,opposite,same⟩ | ⟨edge,opposite,same⟩)) <;>
      refine ⟨fun ⟨⟨insideLeft,insideRight⟩,insideBottom,insideTop⟩ => ?_,?_,?_⟩ <;> linarith
  rintro ⟨outside,horizontal,vertical⟩
  rcases left.eq_or_lt with equal | insideLeft
  · exact Or.inr (Or.inl ⟨by linarith,equal.symm,by linarith⟩)
  rcases right.eq_or_lt with equal | insideRight
  · exact Or.inl (Or.inl ⟨equal,by linarith,vertical⟩)
  rcases bottom.eq_or_lt with equal | insideBottom
  · exact Or.inr (Or.inr ⟨by linarith,equal.symm,by linarith⟩)
  rcases top.eq_or_lt with equal | insideTop
  · exact Or.inl (Or.inr ⟨equal,by linarith,horizontal⟩)
  exact (outside ⟨⟨insideLeft,insideRight⟩,insideBottom,insideTop⟩).elim

private def forgetDirection {X : Type*} [TopologicalSpace X] (relation : X → X → Prop) :
    Quot relation ≃ₜ Quot (fun a b => relation a b ∨ relation b a) := by
  let both a b := relation a b ∨ relation b a
  have forward (a b : X) (pair : relation a b) : Quot.mk both a = Quot.mk both b :=
    Quot.sound (Or.inl pair)
  have backward (a b : X) (pair : both a b) : Quot.mk relation a = Quot.mk relation b :=
    pair.elim Quot.sound fun reversed => (Quot.sound reversed).symm
  exact {
    toFun := Quot.lift _ forward
    invFun := Quot.lift _ backward
    left_inv := by intro point; induction point using Quot.ind with | mk _ => rfl
    right_inv := by intro point; induction point using Quot.ind with | mk _ => rfl
    continuous_toFun := continuous_quot_lift forward continuous_quot_mk
    continuous_invFun := continuous_quot_lift backward continuous_quot_mk }

abbrev AntipodalDisk := Quot (fun a b : Disk => ‖a.val‖ = 1 ∧ b.val = -a.val)

theorem p126_l24 : Nonempty (ProjectiveRectangle ≃ₜ AntipodalDisk) := by
  obtain ⟨chart,preimage,odd⟩ := oddRectangleChart
  let flatten := (Homeomorph.Set.prod (Icc (-3 : ℝ) 3) (Icc (-1 : ℝ) 1)).symm
  let rounded : Strip ≃ₜ Disk := flatten.trans (chart.sets preimage)
  refine ⟨(forgetDirection projectiveSeam).trans (Homeomorph.Quot.congr rounded ?_)⟩
  intro a b
  rw [projectivePairs,preimage,← chart.preimage_interior]
  change (chart (a.1.val,a.2.val) ∉ interior Disk ∧
    (b.1.val,b.2.val) = -(a.1.val,a.2.val)) ↔
    ‖chart (a.1.val,a.2.val)‖ = 1 ∧ chart (b.1.val,b.2.val) = -chart (a.1.val,a.2.val)
  have bounded : ‖chart (a.1.val,a.2.val)‖ ≤ 1 := by
    have member : chart (a.1.val,a.2.val) ∈ Disk := (rounded a).property
    simpa [Disk,mem_closedBall] using member
  rw [← odd,chart.injective.eq_iff]
  refine and_congr ?_ Iff.rfl
  simp only [Disk,interior_closedBall',mem_ball,dist_zero_right,not_lt]
  exact ⟨fun lower => le_antisymm bounded lower,fun equal => equal.ge⟩
abbrev RectangleAndDiskProjectiveModels := p126_l24

end Wilansky.TopologyForAnalysis.Chapter06
