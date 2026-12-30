import Laures.ABasicCourseInTopology.Chapter09.Fibrations
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Topology
open scoped unitInterval Classical

variable {N : Type} [Fintype N]

def horn (N : Type) : Set (I × (N → I)) :=
  {pair | pair.1 = 0 ∨ pair.2 ∈ Cube.boundary N}

theorem closedBoundary (N : Type) [Fintype N] : IsClosed (Cube.boundary N) := by
  unfold Cube.boundary
  simp_rw [setOf_exists,setOf_or]
  exact isClosed_iUnion_of_finite fun index =>
    (isClosed_eq (continuous_apply index) continuous_const).union
      (isClosed_eq (continuous_apply index) continuous_const)

-- The extra index is the distance from the top of the viewing cone to its bottom face.
def faceWeight (face : Option N) (pair : I × (N → I)) : ℝ :=
  match face with
  | none => 1 - pair.1.val / 2
  | some index => |2 * (pair.2 index).val - 1|

def radius (pair : I × (N → I)) :=
  Finset.univ.sup' Finset.univ_nonempty (fun face => faceWeight face pair)

lemma weightBound (pair : I × (N → I)) (face : Option N) :
    faceWeight face pair ≤ radius pair :=
  Finset.le_sup' (fun index => faceWeight index pair) (Finset.mem_univ face)

lemma radiusBounds (pair : I × (N → I)) : 0 < radius pair ∧ radius pair ≤ 1 := by
  constructor
  · exact lt_of_lt_of_le (by unfold faceWeight; linarith [pair.1.property.2])
      (weightBound pair none)
  · apply Finset.sup'_le
    rintro (_|index) _
    · dsimp [faceWeight]; linarith [pair.1.property.1]
    · dsimp [faceWeight]
      rw [abs_le]
      constructor <;> linarith [(pair.2 index).property.1,(pair.2 index).property.2]

lemma radiusContinuous : Continuous (radius (N := N)) := by
  apply Continuous.finset_sup'_apply
  rintro (_|index) _ <;> unfold faceWeight <;> fun_prop

lemma radiusOnHorn {pair : I × (N → I)} (member : pair ∈ horn N) : radius pair = 1 := by
  apply le_antisymm (radiusBounds pair).2
  rcases member with bottom|⟨index,edge⟩
  · simpa [faceWeight,bottom] using weightBound pair none
  · rcases edge with low|high
    · simpa [faceWeight,low] using weightBound pair (some index)
    · have bound := weightBound pair (some index)
      norm_num [faceWeight,high] at bound
      exact bound

lemma hornOfRadiusOne {z : I × (N → I)} (full : radius z = 1) : z ∈ horn N := by
  obtain ⟨face,_,attained⟩ := Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (fun face => faceWeight face z)
  change radius z = faceWeight face z at attained
  rw [full] at attained
  cases face with
  | none =>
    change (1 : ℝ) = 1 - z.1.val / 2 at attained
    exact Or.inl (Subtype.ext (show z.1.val = 0 by linarith))
  | some i =>
    change (1 : ℝ) = |2 * (z.2 i).val - 1| at attained
    refine Or.inr ⟨i,?_⟩
    rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp attained.symm with high|low
    · exact Or.inr (Subtype.ext (show (z.2 i).val = 1 by linarith))
    · exact Or.inl (Subtype.ext (show (z.2 i).val = 0 by linarith))

def rescaleTime (pair : I × (N → I)) : I :=
  ⟨2 - (2 - pair.1.val) / radius pair,by
    obtain ⟨positive,bounded⟩ := radiusBounds pair
    have bottom : 1 - pair.1.val / 2 ≤ radius pair := weightBound pair none
    constructor
    · rw [sub_nonneg,div_le_iff₀ positive]; linarith
    · rw [sub_le_comm,le_div_iff₀ positive]; linarith [pair.1.property.2]⟩

def rescaleAxis (pair : I × (N → I)) (index : N) : I :=
  ⟨(1 + (2 * (pair.2 index).val - 1) / radius pair) / 2,by
    have positive := (radiusBounds pair).1
    have bounds := abs_le.mp (show |2 * (pair.2 index).val - 1| ≤ radius pair from
      weightBound pair (some index))
    have lower : -1 ≤ (2 * (pair.2 index).val - 1) / radius pair :=
      (le_div_iff₀ positive).mpr (by linarith)
    have upper : (2 * (pair.2 index).val - 1) / radius pair ≤ 1 :=
      (div_le_iff₀ positive).mpr (by linarith)
    constructor <;> linarith⟩

def radialExit : C(I × (N → I),I × (N → I)) where
  toFun pair := (rescaleTime pair,rescaleAxis pair)
  continuous_toFun := by
    have neverZero : ∀ pair : I × (N → I), radius pair ≠ 0 := fun pair => (radiusBounds pair).1.ne'
    apply Continuous.prodMk
    · exact (continuous_const.sub ((continuous_const.sub continuous_fst.subtype_val).div
        radiusContinuous neverZero)).subtype_mk _
    · apply continuous_pi
      intro index
      apply Continuous.subtype_mk
      exact (continuous_const.add (Continuous.div (by fun_prop) radiusContinuous neverZero)).div_const _

theorem figure_9_5 (N : Type) [Fintype N] :
    (∀ pair, radialExit (N := N) pair ∈ horn N) ∧ EqOn radialExit id (horn N) := by
  constructor
  · intro pair
    obtain ⟨face,_,maximizes⟩ := Finset.exists_mem_eq_sup'
      Finset.univ_nonempty (fun face => faceWeight face pair)
    have positive := (radiusBounds pair).1
    change radius pair = faceWeight face pair at maximizes
    cases face with
    | none =>
      left
      apply Subtype.ext
      change 2 - (2 - pair.1.val) / radius pair = 0
      change radius pair = 1 - pair.1.val / 2 at maximizes
      field_simp
      linarith
    | some index =>
      right
      refine ⟨index,?_⟩
      change radius pair = |2 * (pair.2 index).val - 1| at maximizes
      rcases (abs_eq positive.le).mp maximizes.symm with upper | lower
      · right
        apply Subtype.ext
        change (1 + (2 * (pair.2 index).val - 1) / radius pair) / 2 = 1
        rw [upper,div_self positive.ne']; norm_num
      · left
        apply Subtype.ext
        change (1 + (2 * (pair.2 index).val - 1) / radius pair) / 2 = 0
        rw [lower,neg_div,div_self positive.ne']; norm_num
  · intro pair member
    have onFace := radiusOnHorn member
    apply Prod.ext
    · apply Subtype.ext
      change 2 - (2 - pair.1.val) / radius pair = pair.1.val
      rw [onFace,div_one]; ring
    · ext index
      change (1 + (2 * (pair.2 index).val - 1) / radius pair) / 2 = (pair.2 index).val
      rw [onFace,div_one]; ring
abbrev RetractCylinderToBottomAndSides := figure_9_5

theorem remark_9_5_2_counterexample :
    ¬ horn Unit ⊆ {pair : I × (Unit → I) | pair.1 = 0} := by
  intro subset
  exact one_ne_zero (subset (show (1,fun _ => 0) ∈ horn Unit from Or.inr ⟨(),Or.inl rfl⟩))
abbrev SideIsNotInBottom := remark_9_5_2_counterexample

end Laures.ABasicCourseInTopology.Chapter09
