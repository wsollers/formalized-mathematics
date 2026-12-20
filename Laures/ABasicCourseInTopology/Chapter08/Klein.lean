import Laures.ABasicCourseInTopology.Chapter08.Universal
import Laures.ABasicCourseInTopology.Chapter08.Operations
import Mathlib.GroupTheory.IndexNormal

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter06 Chapter07

abbrev originOnTorus : Torus := (1,1)
abbrev kleinBasepoint := fold originOnTorus
abbrev kleinFiber := Fiber fold kleinBasepoint
abbrev distinguishedSheet : kleinFiber := ⟨originOnTorus,rfl⟩
abbrev torusImage := imageAt figure_8_3.1 distinguishedSheet
abbrev kleinAction := figure_8_3.1.monodromyPerm kleinBasepoint

def otherSheet (point : kleinFiber) : kleinFiber :=
  ⟨glide.f point.val,((glide.same _ _).mpr (.inr rfl)).trans point.property⟩

lemma sheetDichotomy (x y : kleinFiber) : x = y ∨ x = otherSheet y :=
  ((glide.same _ _).mp (x.property.trans y.property.symm)).imp Subtype.ext Subtype.ext

theorem exercise_8_3_138_action (loop : FundamentalGroup Klein kleinBasepoint) :
    (loop ∈ torusImage ↔ ∀ x, kleinAction loop x = x) ∧
    (loop ∉ torusImage ↔ ∀ x, kleinAction loop x = otherSheet x) := by
  letI := figure_8_3.1.fundamentalGroupMulAction kleinBasepoint
  have fixed : loop ∈ torusImage ↔ kleinAction loop distinguishedSheet = distinguishedSheet := by
    rw [torusImage,theorem_8_3_5_stabilizer]
    rfl
  have interchange (x : kleinFiber) :
      kleinAction loop (otherSheet x) = otherSheet (kleinAction loop x) :=
    deckCommutesWithTransport figure_8_3.1
      ⟨glide.homeo,fun z => (glide.same _ _).mpr (.inr rfl)⟩ loop x
  constructor
  · refine ⟨fun member x => ?_,fun fixesAll => fixed.mpr (fixesAll _)⟩
    rcases sheetDichotomy x distinguishedSheet with rfl|rfl
    · exact fixed.mp member
    rw [interchange,fixed.mp member]
  · constructor
    · intro outside x
      have swaps := (sheetDichotomy (kleinAction loop distinguishedSheet) distinguishedSheet).resolve_left
        (mt fixed.mpr outside)
      rcases sheetDichotomy x distinguishedSheet with rfl|rfl
      · exact swaps
      rw [interchange,swaps]
    intro swaps member
    exact glide.free originOnTorus (congrArg Subtype.val
      ((swaps distinguishedSheet).symm.trans (fixed.mp member)))
abbrev KleinFiberPermutation := exercise_8_3_138_action

def torusLatticeInKlein : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup Klein kleinBasepoint :=
  (FundamentalGroup.map (⟨fold,figure_8_3.1.continuous⟩ : C(Torus,Klein)) originOnTorus).comp
    (p154_l36 originOnTorus).symm.toMonoidHom

theorem exercise_8_3_138_induced :
    Function.Injective torusLatticeInKlein ∧ torusLatticeInKlein.range = kleinAction.ker ∧
      torusLatticeInKlein.range.index = 2 := by
  have image : torusLatticeInKlein.range = torusImage := by
    let induced := FundamentalGroup.map (⟨fold,figure_8_3.1.continuous⟩ : C(Torus,Klein)) originOnTorus
    have sameImage : induced.range = torusImage := by
      unfold torusImage imageAt
      congr 1
      ext loop
      rw [FundamentalGroup.mapOfEq_apply]
      obtain ⟨path⟩ := loop
      rfl
    rw [← sameImage]
    ext loop
    constructor
    · rintro ⟨coordinates,rfl⟩
      exact ⟨(p154_l36 originOnTorus).symm coordinates,rfl⟩
    rintro ⟨torusLoop,rfl⟩
    exact ⟨p154_l36 originOnTorus torusLoop,
      congrArg induced ((p154_l36 originOnTorus).symm_apply_apply _)⟩
  refine ⟨(theorem_8_3_5_injective figure_8_3.1 _).comp (p154_l36 originOnTorus).symm.injective,?_,?_⟩
  · rw [image]
    ext loop
    rw [MonoidHom.mem_ker,Equiv.Perm.ext_iff]
    exact (exercise_8_3_138_action loop).1
  · rw [image,Subgroup.index_eq_card,
      Nat.card_congr (exercise_8_3_139 figure_8_3.1 distinguishedSheet)]
    exact figure_8_3.2 _
abbrev KleinIndexTwoLattice := exercise_8_3_138_induced

abbrev planeProjection : ℝ × ℝ → Klein := fold ∘ Prod.map Wrap Wrap

theorem example_8_5_12_klein : Universal planeProjection := by
  refine ⟨theorem_8_1_5 (remark_8_1_7_prod figure_6_6 figure_6_6) figure_8_3.1
    (fun b => Nat.finite_of_card_ne_zero (by rw [figure_8_3.2]; decide)),inferInstance⟩
abbrev PlaneCoversKlein := example_8_5_12_klein

theorem figure_8_9 (s t : ℝ) :
    planeProjection (s,t+1) = planeProjection (s,t) ∧
    planeProjection (s+1/2,-t) = planeProjection (s,t) := by
  have halfTurn : Wrap (1/2) = -1 := by
    simpa [rising] using congrArg Prod.fst exercise_8_2_135_edges.2.1
  have reflection : Wrap (-t) = (Wrap t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← wrap_add,neg_add_cancel,wrap_zero]
  change fold (Wrap s,Wrap (t+1)) = _ ∧ fold (Wrap (s+1/2),Wrap (-t)) = _
  rw [show Wrap (t+1) = Wrap t from (p125_l36 _ _).mpr ⟨1,by simp⟩,
    wrap_add,halfTurn,reflection,mul_neg_one]
  exact ⟨rfl,(glide.same _ _).mpr (.inr rfl)⟩
abbrev KleinPlaneIdentifications := figure_8_9

end Laures.ABasicCourseInTopology.Chapter08
