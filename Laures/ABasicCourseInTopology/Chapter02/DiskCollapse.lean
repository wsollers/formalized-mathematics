import Laures.ABasicCourseInTopology.Chapter02.Cells
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set Metric OnePoint
open scoped Classical

private def puncture {X : Type*} (S : Set X) (x : X) : OnePoint ↥(Sᶜ) :=
  if h : x ∈ S then ∞ else ↑(⟨x,h⟩ : ↥(Sᶜ))

private theorem punctureContinuous {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsClosed S) : Continuous (puncture S) := by
  rw [continuous_def]
  intro U hU
  let V : Set ↥(Sᶜ) := ((↑) : ↥(Sᶜ) → OnePoint ↥(Sᶜ)) ⁻¹' U
  by_cases hu : ∞ ∈ U
  · have he : (puncture S ⁻¹' U)ᶜ = Subtype.val '' Vᶜ := by
      ext x
      constructor
      · intro hx
        have hn : x ∉ S := fun h => hx (by simp [puncture,h,hu])
        refine ⟨⟨x,hn⟩,?_,rfl⟩
        change ¬ puncture S x ∈ U at hx
        simpa [puncture,hn,V] using hx
      · rintro ⟨x,hx,rfl⟩
        change ¬ puncture S x.val ∈ U
        rw [puncture,dif_neg (show x.val ∉ S from x.property)]
        exact hx
    rw [← isClosed_compl_iff,he]
    exact (((OnePoint.isOpen_def.mp hU).1 hu).image continuous_subtype_val).isClosed
  · have he : puncture S ⁻¹' U = Subtype.val '' V := by
      ext x
      constructor
      · intro hx
        have hn : x ∉ S := fun h => hu (by simpa [puncture,h] using hx)
        refine ⟨⟨x,hn⟩,?_,rfl⟩
        simpa [puncture,hn,V] using hx
      · rintro ⟨x,hx,rfl⟩
        change puncture S x.val ∈ U
        rw [puncture,dif_neg (show x.val ∉ S from x.property)]
        exact hx
    rw [he]
    exact hS.isOpen_compl.isOpenMap_subtype_val V (OnePoint.isOpen_def.mp hU).2

private def collapseOnePoint {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (S : Set X) (hS : IsClosed S) : Collapse S ≃ₜ OnePoint ↥(Sᶜ) := by
  letI : LocallyCompactSpace ↥(Sᶜ) := hS.isOpen_compl.locallyCompactSpace
  let F : C(Collapse S,OnePoint ↥(Sᶜ)) :=
    pushDesc Subtype.val (fun _ : S => ()) ⟨puncture S,punctureContinuous S hS⟩
      ⟨fun _ => ∞,continuous_const⟩ (funext fun x => by
        change puncture S x.val = ∞
        rw [puncture,dif_pos x.property])
  let star := pushRight Subtype.val (fun _ : S => ()) ()
  let G : OnePoint ↥(Sᶜ) → Collapse S :=
    OnePoint.rec star (fun x => collapseMap S x.val)
  have hl : Function.LeftInverse G F := by
    intro z
    induction z using Quot.ind with
    | _ z =>
      cases z with
      | inr _ => rfl
      | inl x =>
        change G (puncture S x) = collapseMap S x
        by_cases hx : x ∈ S
        · rw [puncture,dif_pos hx]
          exact (pushCommutes Subtype.val (fun _ : S => ()) ⟨x,hx⟩).symm
        · rw [puncture,dif_neg hx]
          rfl
  have hr : Function.RightInverse G F := by
    intro z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change puncture S x.val = ↑x
      rw [puncture,dif_neg (show x.val ∉ S from x.property)]
  exact (isHomeomorph_iff_continuous_bijective.mpr
    ⟨F.continuous,hl.injective,hr.surjective⟩).homeomorph F

abbrev diskBoundary (n : ℕ) : Set ↥(Disk n) := {x | x.val ∈ Rim n}

private def diskComplement (n : ℕ) :
    ↥((diskBoundary n)ᶜ) ≃ₜ ↥(ball (0 : Rn n) 1) where
  toFun x := ⟨x.val.val, by
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_ne (disk_norm.mp x.val.property) (fun h => x.property (rim_norm.mpr h))⟩
  invFun x := ⟨⟨x.val,ball_subset_closedBall x.property⟩,by
    intro h
    exact (show ‖x.val‖ < 1 by
      simpa only [mem_ball,dist_zero_right] using x.property).ne (rim_norm.mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_val.subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def example_2_4_16_sphere (n : ℕ) :
    Collapse (diskBoundary n) ≃ₜ ↥(UnitSphere n) := by
  letI : CompactSpace ↥(Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hs : IsClosed (diskBoundary n) := isClosed_sphere.preimage continuous_subtype_val
  let e : ↥((diskBoundary n)ᶜ) ≃ₜ Rn n := (diskComplement n).trans Homeomorph.unitBall.symm
  let p : OnePoint (Rn n) ≃ₜ ↥(Rim (n+1)) :=
    onePointEquivSphereOfFinrankEq (ι := Fin (n+1)) (V := Rn n) (by simp [Rn])
  exact (((collapseOnePoint _ hs).trans e.onePointCongr).trans p).trans
    (Homeomorph.setCongr (Set.ext fun _ => rim_norm))
abbrev DiskWithBoundaryCollapsed := example_2_4_16_sphere

theorem figure_2_8 (n : ℕ) (U : Set ↥(Disk n)) (ho : IsOpen U)
    (hu : Disjoint U (diskBoundary n)) :
    IsOpen ((example_2_4_16_sphere n ∘ collapseMap (diskBoundary n)) '' U) := by
  rw [image_comp]
  apply (example_2_4_16_sphere n).isOpenMap
  have he : collapseMap (diskBoundary n) ⁻¹' (collapseMap (diskBoundary n) '' U) = U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      rcases (example_2_4_16_kernel _ y x).mp h with rfl|⟨hb,_⟩
      · exact hy
      · exact (Set.disjoint_left.mp hu hy hb).elim
    · exact fun hx => ⟨x,hx,rfl⟩
  have hpre : IsOpen (collapseMap (diskBoundary n) ⁻¹' (collapseMap (diskBoundary n) '' U)) :=
    by rwa [he]
  apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
  exact isOpen_sum_iff.mpr ⟨hpre,isOpen_discrete _⟩
abbrev OpenPatchesOffTheRim := figure_2_8

end Laures.ABasicCourseInTopology.Chapter02
