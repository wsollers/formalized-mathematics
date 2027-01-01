import Laures.ABasicCourseInTopology.Chapter07.SurfaceShapes
import Laures.ABasicCourseInTopology.Chapter07.PlaneShape
import Laures.ABasicCourseInTopology.Chapter07.Surgery

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- Every connected sum of projective planes has its standard relation as rim word. -/
theorem crosscapShape {j : ℕ} {X : TopCat} (h : CrosscapModels (j+1) X) :
    Shape X (squares (j+1)) := by
  generalize hm : j+1 = m at h
  induction h generalizing j with
  | plane =>
    obtain rfl : j = 0 := by omega
    exact squares_one ▸ planeShape.trans firstSingle
  | @attach k X h n ih =>
    have S := ih rfl
    obtain rfl : j = k+1 := by omega
    change Shape (neckSum n) (squares (k+1+1))
    exact squares_succ (k+1) ▸ (S.join planeShape (squaresTurnable k) squareTurnable n).trans
      (joinFree (lastSingle (k+1)))

theorem crosscap_pos {k : ℕ} {X : TopCat} (h : CrosscapModels k X) : 0 < k := by
  cases h <;> omega

theorem p157_l10 {g : ℕ} {X : TopCat} (h : HandleModels g X) (x : X) :
    Nonempty (FundamentalGroup X x ≃* HandleGroup g) := by
  cases g with
  | zero =>
    cases h
    letI := theorem_7_2_8 2 le_rfl
    letI : Subsingleton (FundamentalGroup ↥(UnitSphere 2) x) := inferInstance
    letI : IsEmpty (Pairs 0) := by unfold Pairs; infer_instance
    letI : Subsingleton (HandleGroup 0) := (QuotientGroup.mk'_surjective _).subsingleton
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1, map_mul' := fun _ _ => Subsingleton.elim _ _,
             left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _ }⟩
  | succ g => exact (handleShape h).closing x
abbrev HandleSurfaceGroup := @p157_l10

theorem p157_l34 {k : ℕ} {X : TopCat} (h : CrosscapModels k X) (x : X) :
    Nonempty (FundamentalGroup X x ≃* CrosscapGroup k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (crosscap_pos h).ne'
  exact (crosscapShape h).closing x
abbrev CrosscapSurfaceGroup := @p157_l34

theorem handleNonempty {g : ℕ} {X : TopCat} (h : HandleModels g X) : Nonempty X := by
  cases g with
  | zero => cases h; exact ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  | succ g =>
    generalize hm : g+1 = m at h
    induction h generalizing g with
    | sphere => omega
    | torus => exact ⟨((1,1) : Torus)⟩
    | @attach k X h n ih =>
      letI := (handleShape h).t2
      letI := torusShape.t2
      obtain ⟨e,i,d,j,⟨J⟩⟩ := neckJoined (handleShape h).charts torusShape.charts n
      exact ⟨J.a ⟨e (boundaryIn 1),fun q => boundaryNotMiddle 1 (i q)⟩⟩

theorem p157_l25 {g h : ℕ} {X Y : TopCat} (a : HandleModels g X) (b : HandleModels h Y)
    (ne : g ≠ h) : IsEmpty (X ≃ₕ Y) ∧ IsEmpty (X ≃ₜ Y) := by
  have no : IsEmpty (X ≃ₕ Y) := ⟨fun f => by
    obtain ⟨x⟩ := handleNonempty a
    obtain ⟨φ⟩ := p157_l10 a x
    obtain ⟨ψ⟩ := p157_l10 b (f x)
    exact ne (p157_l24 (φ.symm.trans ((corollary_7_1_17 f x).trans ψ)))⟩
  exact ⟨no,⟨fun f => no.false f.toHomotopyEquiv⟩⟩
abbrev GenusIsHomotopyInvariant := @p157_l25

theorem p158_l19_surfaces {g k : ℕ} {X Y : TopCat} (a : HandleModels g X)
    (b : CrosscapModels k Y) (x : X) (y : Y) :
    IsEmpty (FundamentalGroup X x ≃* FundamentalGroup Y y) := by
  obtain ⟨φ⟩ := p157_l10 a x
  obtain ⟨ψ⟩ := p157_l34 b y
  exact ⟨fun f => (p158_l19 (crosscap_pos b)).false (ψ.symm.trans (f.symm.trans φ))⟩
abbrev TwoSurfaceFamiliesDiffer := @p158_l19_surfaces

theorem crosscapNonempty {k : ℕ} {X : TopCat} (h : CrosscapModels k X) : Nonempty X := by
  induction h with
  | plane => exact ⟨Strip.hole⟩
  | @attach k X h n ih =>
    letI := (crosscapShape h).t2
    letI := planeShape.t2
    obtain ⟨e,i,d,j,⟨J⟩⟩ := neckJoined (crosscapShape h).charts planeShape.charts n
    exact ⟨J.a ⟨e (boundaryIn 1),fun q => boundaryNotMiddle 1 (i q)⟩⟩

theorem p158_l31_spaces {j k : ℕ} {X Y : TopCat} (a : CrosscapModels j X)
    (b : CrosscapModels k Y) (ne : j ≠ k) : IsEmpty (X ≃ₕ Y) := ⟨fun f => by
  obtain ⟨x⟩ := crosscapNonempty a
  obtain ⟨φ⟩ := p157_l34 a x
  obtain ⟨ψ⟩ := p157_l34 b (f x)
  exact ne (p158_l31 (φ.symm.trans ((corollary_7_1_17 f x).trans ψ)))⟩
abbrev CrosscapCountIsHomotopyInvariant := @p158_l31_spaces

/-- Both orientations occur, because an automorphism of the free group inverts the commutator. -/
theorem p156_l35 (e : PlaneDisk → Torus) (h : IsEmbedding e) :
    (∃ φ : FundamentalGroup {z : Torus // z ≠ e ⟨0,by simp⟩} (p156_l34 e h 1) ≃* FreeGroup Bool,
      φ ⟦rope (p156_l34 e h)⟧ = BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) ∧
    ∃ φ : FundamentalGroup {z : Torus // z ≠ e ⟨0,by simp⟩} (p156_l34 e h 1) ≃* FreeGroup Bool,
      φ ⟦rope (p156_l34 e h)⟧ = (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))⁻¹ := by
  obtain ⟨φ,k⟩ := torusShape.rims ⟨e,h.continuous⟩ h.injective
  obtain ⟨ψ,l⟩ := commutatorTurnable
  exact ⟨⟨φ,k⟩,⟨φ.trans ψ,(congrArg ψ k).trans l⟩⟩
abbrev DiskRimIsCommutator := @p156_l35

theorem doubleTorusShape (n : Neck Torus Torus) : Shape (DoubleTorus n) (handles 2) :=
  handleShape (.attach .torus n)

theorem p156_l47 (n : Neck Torus Torus) (x : DoubleTorus n) :
    Nonempty (FundamentalGroup (DoubleTorus n) x ≃* PresentedGroup
      {BoundaryWord (FreeGroup.of (0,false)) (FreeGroup.of (0,true)) *
        BoundaryWord (FreeGroup.of ((1 : Fin 2),false)) (FreeGroup.of (1,true))}) := by
  have := (doubleTorusShape n).closing x
  simpa only [handles,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one] using! this
abbrev PretzelPresentation := @p156_l47

/-- Deleting an interior point of an open disk leaves a circle up to homotopy. -/
def chartOverlap {X : Type*} [TopologicalSpace X] (c : C(ℂ,X)) (h : IsOpenEmbedding c) (p : ℂ) :
    Circle ≃ₕ ↥({x : X | x ≠ c p} ∩ range c) := by
  let B : ℂ ≃ₜ ↥(range c) := h.isEmbedding.toHomeomorph
  let A : {z : ℂ // z ≠ 0} ≃ₜ ↥({x : X | x ≠ c p} ∩ range c) :=
    { toFun := fun z => ⟨c (z.val+p),fun q => z.property (by simpa using h.injective q),mem_range_self _⟩
      invFun := fun y => ⟨B.symm ⟨y.val,y.property.2⟩ - p,fun q => y.property.1 (by
        have := congrArg Subtype.val (B.apply_symm_apply ⟨y.val,y.property.2⟩)
        change c (B.symm ⟨y.val,y.property.2⟩) = y.val at this
        rw [← this,sub_eq_zero.mp q])⟩
      left_inv := fun z => Subtype.ext (by
        change B.symm (B (z.val+p)) - p = z.val
        rw [B.symm_apply_apply,add_sub_cancel_right])
      right_inv := fun y => Subtype.ext (by
        change c (B.symm ⟨y.val,y.property.2⟩ - p + p) = y.val
        rw [sub_add_cancel]
        exact congrArg Subtype.val (B.apply_symm_apply ⟨y.val,y.property.2⟩))
      continuous_toFun := (c.continuous.comp (by fun_prop)).subtype_mk _
      continuous_invFun := ((B.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).sub continuous_const).subtype_mk _ }
  exact planeRetract.symm.trans A.toHomotopyEquiv

theorem p156_l44 (n : Neck Torus Torus) :
    (∀ x : DoubleTorus n, ∃ c : C(ℂ,DoubleTorus n), IsOpenEmbedding c ∧ c 0 = x) ∧
    ∀ (c : C(ℂ,DoubleTorus n)), IsOpenEmbedding c → ∀ p : ℂ,
      TwoOpen {x | x ≠ c p} (range c) ∧
        Nonempty (↥({x : DoubleTorus n | x ≠ c p} ∩ range c) ≃ₕ Circle) := by
  letI := (doubleTorusShape n).t2
  refine ⟨(doubleTorusShape n).charts,fun c h p => ⟨⟨isOpen_ne,h.isOpen_range,?_⟩,
    ⟨(chartOverlap c h p).symm⟩⟩⟩
  refine eq_univ_of_forall fun y => ?_
  by_cases q : y = c p
  · exact .inr ⟨p,q.symm⟩
  · exact .inl q
abbrev PretzelOverlap := @p156_l44
end Laures.ABasicCourseInTopology.Chapter07
