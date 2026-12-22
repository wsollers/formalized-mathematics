import Laures.ABasicCourseInTopology.Chapter07.Groupoids
import Laures.ABasicCourseInTopology.Chapter02.Cells
import Laures.ABasicCourseInTopology.Chapter03.QuotientSeparation
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Set Topology
open scoped unitInterval

namespace Cubical
variable {X : Type} [TopologicalSpace X]

def star (A : Set X) : Collapse A := pushRight Subtype.val (fun _ : A => ()) ()
lemma atStar (A : Set X) (x : X) : collapseMap A x = star A ↔ x ∈ A := by
  let f : X ⊕ Unit → Prop := Sum.elim (· ∈ A) (fun _ => True)
  have k : ∀ a b, Seam (Subtype.val : A → X) (fun _ => ()) a b → f a = f b := by
    rintro _ _ ⟨z⟩
    exact eq_true z.property
  exact ⟨fun h => Eq.mpr (congrArg (Quot.lift f k) h) trivial,
    fun hx => pushCommutes Subtype.val (fun _ : A => ()) ⟨x,hx⟩⟩

def compactify [CompactSpace X] [T2Space X] {A : Set X} (h : IsClosed A) :
    Collapse A ≃ₜ OnePoint ↥(Aᶜ) := by
  letI := Chapter03.exercise_3_2_60 h
  let f : ↥(Aᶜ) → Collapse A := fun x => collapseMap A x.val
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext (((example_2_4_16_kernel A _ _).mp e).resolve_right fun d => x.property d.1)
  have op : IsOpenMap f := by
    intro U hu
    have e : collapseMap A ⁻¹' (f '' U) = Subtype.val '' U := by
      ext x
      constructor
      · rintro ⟨y,hy,k⟩
        exact ⟨y,hy,((example_2_4_16_kernel A _ _).mp k).resolve_right fun d => y.property d.1⟩
      rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,rfl⟩
    apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
    exact isOpen_sum_iff.mpr ⟨show IsOpen (collapseMap A ⁻¹' (f '' U)) by
      rw [e]; exact h.isOpen_compl.isOpenMap_subtype_val _ hu,isOpen_discrete _⟩
  have emb : IsOpenEmbedding f := isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(collapseMap A).continuous.comp continuous_subtype_val,inj,op⟩
  have ran : range f = {star A}ᶜ := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩ e
      exact x.property ((atStar A _).mp e)
    induction z using Quot.ind with
    | _ z =>
      cases z with
      | inl x => exact fun e => ⟨⟨x,fun k => e ((atStar A x).mpr k)⟩,rfl⟩
      | inr _ => exact fun e => (e rfl).elim
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq _ f emb.toIsEmbedding ran).symm

abbrev wall (n : ℕ) := Cube.boundary (Fin n)
lemma closed (n : ℕ) : IsClosed (wall n) := by
  rw [show wall n = ⋃ i : Fin n, {z : Fin n → I | z i = 0} ∪ {z | z i = 1} by
    ext; simp [wall,Cube.boundary]]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

abbrev OpenUnit := ↥(Ioo (-1 : ℝ) 1)

def centered (n : ℕ) : ↥((wall n)ᶜ) ≃ₜ (Fin n → OpenUnit) where
  toFun z i := ⟨2 * (z.val i).val - 1,by
    have h := (z.val i).property
    have a : (z.val i).val ≠ 0 := fun e => z.property ⟨i,Or.inl (Subtype.ext e)⟩
    have b : (z.val i).val ≠ 1 := fun e => z.property ⟨i,Or.inr (Subtype.ext e)⟩
    constructor <;> linarith [lt_of_le_of_ne h.1 a.symm,lt_of_le_of_ne h.2 b]⟩
  invFun z := ⟨fun i => ⟨((z i).val+1)/2,by
    constructor <;> linarith [(z i).property.1,(z i).property.2]⟩,by
    rintro ⟨i,h|h⟩
    · have : ((z i).val+1)/2 = 0 := congrArg Subtype.val h
      linarith [(z i).property.1]
    have : ((z i).val+1)/2 = 1 := congrArg Subtype.val h
    linarith [(z i).property.2]⟩
  left_inv _ := Subtype.ext (funext fun _ => Subtype.ext (by dsimp; ring))
  right_inv _ := funext fun _ => Subtype.ext (by dsimp; ring)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (continuous_const.mul ((continuous_apply i).comp
      continuous_subtype_val).subtype_val).sub continuous_const
  continuous_invFun := by fun_prop

def sphere (n : ℕ) : Collapse (wall n) ≃ₜ ↥(UnitSphere n) := by
  let e := (centered n).trans (Homeomorph.piCongrRight
    (fun _ => (orderIsoIooNegOneOne ℝ).symm.toHomeomorph))
  let r : OnePoint (Fin n → ℝ) ≃ₜ ↥(Rim (n+1)) :=
    onePointEquivSphereOfFinrankEq (ι := Fin (n+1)) (V := Fin n → ℝ) (by simp)
  exact (((compactify (closed n)).trans e.onePointCongr).trans r).trans
    (Homeomorph.setCongr (Set.ext fun _ => rim_norm))

def based {Y : Type*} [TopologicalSpace Y] (y : Y) (n : ℕ)
    (e : Collapse (wall n) ≃ₜ ↥(UnitSphere n)) :
    ↥(GenLoop (Fin n) Y y) ≃ {f : C(↥(UnitSphere n),Y) // f (e (star (wall n))) = y} where
  toFun p := ⟨(pushDesc Subtype.val (fun _ : wall n => ()) p.val
    (ContinuousMap.const Unit y) (funext fun z => p.property _ z.property)).comp
      ⟨e.symm,e.symm.continuous⟩,by simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        Homeomorph.symm_apply_apply]; rfl⟩
  invFun f := ⟨(f.val.comp ⟨e,e.continuous⟩).comp (collapseMap (wall n)),fun z hz =>
    (congrArg (fun w => f.val (e w)) ((atStar (wall n) z).mpr hz)).trans f.property⟩
  left_inv p := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
    rfl
  right_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
    induction z using Quot.ind with
    | _ z =>
      cases z with
      | inl _ => rfl
      | inr _ => exact f.property.symm

end Cubical

theorem p142_l32 {Y : Type*} [TopologicalSpace Y] (y : Y) (n : ℕ) :
    ∃ e : Collapse (Cube.boundary (Fin n)) ≃ₜ ↥(UnitSphere n),
      Nonempty (↥(GenLoop (Fin n) Y y) ≃
        {f : C(↥(UnitSphere n),Y) // f (e (Cubical.star (Cubical.wall n))) = y}) :=
  ⟨Cubical.sphere n,⟨Cubical.based y n _⟩⟩
abbrev CubeLoopsOnSphere := @p142_l32

end Laures.ABasicCourseInTopology.Chapter07
