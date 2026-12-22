import Mathlib.Topology.Path
import Mathlib.CategoryTheory.Category.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Set CategoryTheory

variable {X : Type*} [TopologicalSpace X] {x y z w : X}

-- Constant tails give a common domain even when parenthesizations differ.
@[ext] structure p112_l17 (x y : X) where
  len : ℝ
  curve : C(ℝ,X)
  nonneg : 0 ≤ len
  before : ∀ t, t ≤ 0 → curve t = x
  after : ∀ t, len ≤ t → curve t = y
abbrev Moore := @p112_l17

def p112_l21 (x y : X) : p112_l17 x y ≃
    Σ l : Set.Ici (0 : ℝ), {p : C(↥(Icc (0 : ℝ) l.val),X) //
      p ⟨0,le_rfl,l.property⟩ = x ∧ p ⟨l.val,l.property,le_rfl⟩ = y} where
  toFun p := ⟨⟨p.len,p.nonneg⟩,⟨⟨fun t => p.curve t.val,p.curve.continuous.comp
    continuous_subtype_val⟩,p.before 0 le_rfl,p.after _ le_rfl⟩⟩
  invFun q := {
    len := q.1.val
    nonneg := q.1.property
    curve := ⟨IccExtend q.1.property q.2.val,q.2.val.continuous.Icc_extend'⟩
    before := fun _ h => (IccExtend_of_le_left _ _ h).trans q.2.property.1
    after := fun _ h => (IccExtend_of_right_le _ _ h).trans q.2.property.2 }
  left_inv p := by
    apply p112_l17.ext
    · rfl
    ext t
    change IccExtend p.nonneg (fun s => p.curve s.val) t = p.curve t
    rcases le_total t 0 with h | h
    · rw [IccExtend_of_le_left _ _ h, p.before t h]; exact p.before 0 le_rfl
    rcases le_total p.len t with k | k
    · rw [IccExtend_of_right_le _ _ k, p.after t k]; exact p.after _ le_rfl
    exact IccExtend_of_mem _ _ ⟨h,k⟩
  right_inv := by
    rintro ⟨l,p⟩
    refine congrArg (Sigma.mk l) (Subtype.ext (ContinuousMap.ext fun t => ?_))
    exact IccExtend_of_mem _ p.val t.property
abbrev MooreIntervalDescription := @p112_l21

def p112_l23 (p : p112_l17 x y) (q : p112_l17 y z) : p112_l17 x z where
  len := p.len + q.len
  nonneg := add_nonneg p.nonneg q.nonneg
  curve := ⟨fun t => if t ≤ p.len then p.curve t else q.curve (t-p.len),
    Continuous.if_le p.curve.continuous (q.curve.continuous.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const (by
        intro t h
        change t = p.len at h
        subst t
        simpa only [Function.comp_apply,id_eq,sub_self] using
          (p.after _ le_rfl).trans (q.before 0 le_rfl).symm)⟩
  before t h := (if_pos (h.trans p.nonneg)).trans (p.before t h)
  after t h := by
    change (if t ≤ p.len then p.curve t else q.curve (t - p.len)) = z
    split
    · rw [p.after t (by linarith [q.nonneg]), ← q.before 0 le_rfl]
      exact q.after 0 (by linarith)
    · exact q.after _ (by linarith)
abbrev MooreComposite := @p112_l23

def p112_l33_id (x : X) : p112_l17 x x :=
  ⟨0,ContinuousMap.const ℝ x,le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩
abbrev ZeroDuration := @p112_l33_id

theorem p112_l33_assoc (p : p112_l17 x y) (q : p112_l17 y z) (r : p112_l17 z w) :
    p112_l23 (p112_l23 p q) r = p112_l23 p (p112_l23 q r) := by
  apply p112_l17.ext (add_assoc _ _ _)
  ext t
  simp only [p112_l23,ContinuousMap.coe_mk,sub_add_eq_sub_sub]
  split_ifs <;> first | rfl | linarith [q.nonneg]
abbrev MooreAssociative := @p112_l33_assoc

def p112_l20 (X : Type*) [TopologicalSpace X] : Category X where
  Hom := p112_l17
  id := p112_l33_id
  comp := p112_l23
  assoc := p112_l33_assoc
  id_comp := by
    intro x y p
    apply p112_l17.ext (zero_add _)
    ext t
    simp only [p112_l23,p112_l33_id,ContinuousMap.coe_mk,ContinuousMap.const_apply,sub_zero]
    split
    · exact (p.before _ ‹_›).symm
    · rfl
  comp_id := by
    intro x y p
    apply p112_l17.ext (add_zero _)
    ext t
    simp only [p112_l23,p112_l33_id,ContinuousMap.coe_mk,ContinuousMap.const_apply]
    split
    · rfl
    · exact (p.after _ (by linarith)).symm
abbrev MooreCategory := p112_l20

end Laures.ABasicCourseInTopology.Chapter06
