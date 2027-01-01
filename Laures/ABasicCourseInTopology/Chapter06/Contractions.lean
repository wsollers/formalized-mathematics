import Laures.ABasicCourseInTopology.Chapter06.HomotopyCategory
import Laures.ABasicCourseInTopology.Chapter02.Cells
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 ContinuousMap NormedSpace Set Topology
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def example_6_3_10_homeo (e : X ≃ₜ Y) : X ≃ₕ Y := e.toHomotopyEquiv
abbrev HomeomorphismGivesHomotopyEquivalence := @example_6_3_10_homeo

def example_6_3_10_euclidean (n : ℕ) (g : C(Unit,Rn n)) : Rn n ≃ₕ Unit where
  toFun := ContinuousMap.const _ ()
  invFun := g
  left_inv := ⟨Homotopy.affine _ _⟩
  right_inv := by
    have h : (ContinuousMap.const (Rn n) ()).comp g = ContinuousMap.id Unit :=
      ContinuousMap.ext fun _ => Subsingleton.elim _ _
    rw [h]
abbrev EuclideanProjection := example_6_3_10_euclidean

theorem example_6_3_10_converse :
    SameHomotopyType ℝ Unit ∧ ¬ Nonempty (ℝ ≃ₜ Unit) := by
  refine ⟨ContractibleSpace.hequiv_unit ℝ,?_⟩
  rintro ⟨e⟩
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))
abbrev HomotopyTypeDoesNotDetermineTopology := example_6_3_10_converse

def figure_6_5 {S : Set E} {a : E} (ha : a ∈ S) (h : StarConvex ℝ a S) :
    Homotopy (ContinuousMap.const S (⟨a,ha⟩ : S)) (ContinuousMap.id S) where
  toFun z := ⟨(1-z.1.val) • a + z.1.val • z.2.val,
    h z.2.property (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)
abbrev StarContraction := @figure_6_5

theorem example_6_3_10_star {S : Set E} {a : E} (ha : a ∈ S) (h : StarConvex ℝ a S) :
    ContractibleSpace S := h.contractibleSpace ⟨a,ha⟩
abbrev StarShapedContractible := @example_6_3_10_star

theorem p123_l12_counterexample : Convex ℝ (∅ : Set ℝ) ∧ ¬ ContractibleSpace ↥(∅ : Set ℝ) := by
  refine ⟨convex_empty,fun h => ?_⟩
  obtain ⟨x,_⟩ := id_nullhomotopic ↥(∅ : Set ℝ)
  exact x.property
abbrev EmptyConvexNotContractible := p123_l12_counterexample

-- `hne : S.Nonempty` added because of Errata Laures-016.
theorem p123_l12_corrected {S : Set E} (h : Convex ℝ S) (hne : S.Nonempty) :
    ContractibleSpace S := h.contractibleSpace hne
abbrev NonemptyConvexContractible := @p123_l12_corrected

theorem normOneNonzero {x : E} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

theorem sameMap {f g : C(X,Y)} (h : ∀ x, f x = g x) : f.Homotopic g :=
  (ContinuousMap.ext h : f = g) ▸ Homotopic.refl f

theorem radial_nonzero (x : E) (hx : x ≠ 0) (t : I) :
    (1-t.val) • normalize x + t.val • x ≠ 0 := by
  rw [NormedSpace.normalize,smul_smul,← add_smul]
  have hn := norm_pos_iff.mpr hx
  refine smul_ne_zero (ne_of_gt ?_) hx
  rcases eq_or_lt_of_le t.property.1 with h|h
  · rw [← h]; simp [hn]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2)
    (inv_nonneg.mpr hn.le)) h

def example_6_3_10_radial (n : ℕ) : {x : Rn n // x ≠ 0} ≃ₕ ↥(Rim n) where
  toFun := ⟨fun x => ⟨normalize x.val,rim_norm.mpr (norm_normalize x.property)⟩,
    ((continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
      continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun x => ⟨x.val,normOneNonzero (rim_norm.mp x.property)⟩,continuous_subtype_val.subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun z => ⟨_,radial_nonzero z.2.val z.2.property z.1⟩
    continuous_toFun := by
      dsimp [NormedSpace.normalize]
      have h : ∀ x : I × {v : Rn n // v ≠ 0}, ‖x.2.val‖ ≠ 0 :=
        fun x => norm_ne_zero_iff.mpr x.2.property
      fun_prop (disch := exact h _)
    map_zero_left := fun x => Subtype.ext (by simp)
    map_one_left := fun x => Subtype.ext (by simp) }⟩
  right_inv := by
    exact sameMap fun x => Subtype.ext (normalize_eq_self_of_norm_eq_one (rim_norm.mp x.property))
abbrev PuncturedSpaceRetract := example_6_3_10_radial

def example_6_3_10_paths : Paths X ≃ₕ X where
  toFun := ⟨fun p => p 0,continuous_eval_const _⟩
  invFun := p110_l09
  left_inv := ⟨{
    toContinuousMap := (⟨fun z => z.1.2 (z.1.1*z.2),by fun_prop⟩ :
      C((I × Paths X) × I,X)).curry
    map_zero_left := fun p => ContinuousMap.ext fun t =>
      congrArg p (zero_mul t)
    map_one_left := fun p => ContinuousMap.ext fun t =>
      congrArg p (one_mul t) }⟩
  right_inv := Homotopic.refl _
abbrev StartingPointEquivalence := @example_6_3_10_paths

def p121_l32 : Classes I X ≃ Components X :=
  example_6_3_6_interval.trans (p124_l26 example_6_3_10_paths)
abbrev PathsClassifiedByStartingComponents := @p121_l32

def ray {n : ℕ} (t : I) (v : Rim n) : Disk n :=
  ⟨t.val • v.val,disk_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,rim_norm.mp v.property,mul_one]
    exact t.property.2)⟩

def coneMap (n : ℕ) : C(Unit ⊕ (I × ↥(Rim n)),↥(Disk n)) :=
  ⟨Sum.elim (fun _ => ⟨0,disk_norm.mpr (by simp)⟩) (fun z => ray z.1 z.2),
    continuous_const.sumElim (show Continuous (fun z : I × ↥(Rim n) => ray z.1 z.2) by
      unfold ray
      fun_prop)⟩

theorem coneSurj (n : ℕ) : Function.Surjective (coneMap n) := by
  intro x
  by_cases h : x.val = 0
  · exact ⟨.inl (),Subtype.ext h.symm⟩
  exact ⟨.inr (⟨‖x.val‖,norm_nonneg _,disk_norm.mp x.property⟩,
    ⟨normalize x.val,rim_norm.mpr (norm_normalize h)⟩),Subtype.ext (norm_smul_normalize _)⟩

theorem exercise_6_3_104 {n : ℕ} (f : C(↥(Rim n),X)) :
    f.Nullhomotopic ↔ ∃ g : C(↥(Disk n),X), g.comp (rimIn n) = f := by
  constructor
  · rintro ⟨x,⟨H⟩⟩
    let F : Unit ⊕ (I × ↥(Rim n)) → X := Sum.elim (fun _ => x) H.symm
    let g : ↥(Disk n) → X := fun y => if h : y.val = 0 then x else
      H.symm (⟨‖y.val‖,norm_nonneg _,disk_norm.mp y.property⟩,
        ⟨normalize y.val,rim_norm.mpr (norm_normalize h)⟩)
    have e : g ∘ coneMap n = F := by
      funext z
      rcases z with _|⟨t,v⟩
      · exact dif_pos rfl
      · by_cases ht : t = 0
        · subst t
          exact (dif_pos (show (ray 0 v).val = 0 by simp [ray])).trans (H.symm.apply_zero v).symm
        have h : t.val ≠ 0 := fun h => ht (Subtype.ext h)
        have hv := normOneNonzero (rim_norm.mp v.property)
        have hr : ‖(ray t v).val‖ = t.val := by
          simp [ray,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,rim_norm.mp v.property]
        have hr' : normalize (ray t v).val = v.val := by
          rw [NormedSpace.normalize,hr]
          exact inv_smul_smul₀ h _
        change g (ray t v) = H.symm (t,v)
        unfold g
        rw [dif_neg (show (ray t v).val ≠ 0 from smul_ne_zero h hv)]
        exact congrArg H.symm (Prod.ext (Subtype.ext hr) (Subtype.ext hr'))
    have hc := (coneMap n).continuous
    have hq := hc.isClosedMap.isQuotientMap hc (coneSurj n)
    refine ⟨⟨g,hq.continuous_iff.mpr (by rw [e]; exact continuous_const.sumElim H.symm.continuous)⟩,?_⟩
    ext v
    have he := congrFun e (.inr (1,v))
    change g (ray 1 v) = H.symm (1,v) at he
    rw [show ray 1 v = rimIn n v from Subtype.ext (by simp [ray,rimIn]),H.symm.apply_one] at he
    exact he
  · rintro ⟨g,rfl⟩
    letI : ContractibleSpace ↥(Disk n) :=
      (convex_closedBall _ _).contractibleSpace ⟨0,disk_norm.mpr (by simp)⟩
    exact ((id_nullhomotopic ↥(Disk n)).comp_right g).comp_left _
abbrev NullSphereMapExtends := @exercise_6_3_104

end Laures.ABasicCourseInTopology.Chapter06
