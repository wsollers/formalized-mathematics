import Wilansky.TopologyForAnalysis.Chapter05.ClassifyingSubspaces
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology Filter

namespace IntervalRows

def piece (n : ℕ) : Set ℝ := Ioo (-6 - 3*n) (-4 - 3*n)
def rows := ⋃ n, piece n
def marks := range ((↑) : ℕ → ℝ)
def extra := Ico (-3:ℝ) (-1)
def source := rows ∪ marks
def target := rows ∪ extra ∪ marks

private theorem below {x : ℝ} (hit : x ∈ rows) : x < -4 := by
  obtain ⟨n,inside⟩ := mem_iUnion.mp hit
  linarith [inside.2,Nat.cast_nonneg (α := ℝ) n]
private theorem nonnegative {x : ℝ} (hit : x ∈ marks) : 0 ≤ x := by
  obtain ⟨n,rfl⟩ := hit
  positivity

private def carries (S T : Set ℝ) :=
  ∃ f : ℝ → ℝ, (∀ x ∈ S, ContinuousAt f x) ∧ BijOn f S T

private theorem join {A B C D : Set ℝ} (cut : ℝ) (left : ∀ x ∈ A, x < cut)
    (right : ∀ x ∈ B, cut < x) (separate : Disjoint C D)
    (first : carries A C) (second : carries B D) : carries (A ∪ B) (C ∪ D) := by
  obtain ⟨f,regularF,bijectionF⟩ := first
  obtain ⟨g,regularG,bijectionG⟩ := second
  let h (x : ℝ) := if x < cut then f x else g x
  have onLeft : BijOn h A C := bijectionF.congr fun x hit => (if_pos (left x hit)).symm
  have onRight : BijOn h B D := bijectionG.congr fun x hit => (if_neg (right x hit).not_gt).symm
  refine ⟨h,?_,onLeft.union onRight ?_⟩
  · rintro x (hit | hit)
    · apply (regularF x hit).congr
      filter_upwards [isOpen_Iio.mem_nhds (left x hit)] with y small
      exact (if_pos small).symm
    · apply (regularG x hit).congr
      filter_upwards [isOpen_Ioi.mem_nhds (right x hit)] with y large
      exact (if_neg (not_lt.mpr (le_of_lt large))).symm
  · have apart : Disjoint A B := disjoint_left.mpr fun x a b => (left x a).not_gt (right x b)
    exact (injOn_union apart).mpr ⟨onLeft.injOn,onRight.injOn,fun _ a _ b same =>
      disjoint_left.mp separate (onLeft.mapsTo a) (same.symm ▸ onRight.mapsTo b)⟩

private theorem shiftRows : carries rows (rows ∪ Ioo (-3) (-1)) := by
  refine ⟨fun x => x + 3,fun _ _ => by fun_prop,?_,?_,?_⟩
  · intro x hit
    obtain ⟨n,inside⟩ := mem_iUnion.mp hit
    cases n with
    | zero => right; norm_num [piece] at inside; constructor <;> linarith
    | succ n =>
      left; apply mem_iUnion.mpr; refine ⟨n,?_⟩
      simp only [piece,mem_Ioo,Nat.cast_succ] at inside ⊢
      constructor <;> linarith
  · exact fun _ _ _ _ same => add_right_cancel same
  · rintro y (hit | hit)
    · obtain ⟨n,inside⟩ := mem_iUnion.mp hit
      refine ⟨y-3,mem_iUnion.mpr ⟨n+1,?_⟩,by ring⟩
      simp only [piece,mem_Ioo,Nat.cast_add,Nat.cast_one] at inside ⊢
      constructor <;> linarith
    · exact ⟨y-3,mem_iUnion.mpr ⟨0,by norm_num [piece]; constructor <;> linarith [hit.1,hit.2]⟩,
        by ring⟩

private theorem shiftMarks : carries marks ({-3} ∪ marks) := by
  let rest := range (fun n : ℕ => (n:ℝ)+1)
  have split : marks = {0} ∪ rest := by
    ext x
    constructor
    · rintro ⟨(_ | n),rfl⟩
      · left; simp
      · exact .inr ⟨n,by simp⟩
    · rintro (rfl | ⟨n,rfl⟩)
      · exact ⟨0,by simp⟩
      · exact ⟨n+1,by simp⟩
  conv => lhs; rw [split]
  apply join (1/2) (by rintro _ rfl; norm_num)
    (by rintro _ ⟨n,rfl⟩; linarith [Nat.cast_nonneg (α := ℝ) n])
    (disjoint_left.mpr (by rintro x rfl hit; linarith [nonnegative hit]))
  · exact ⟨fun _ => -3,fun _ _ => continuousAt_const,bijOn_singleton.mpr rfl⟩
  · refine ⟨fun x => x-1,fun _ _ => by fun_prop,?_,?_,?_⟩
    · rintro _ ⟨n,rfl⟩; exact ⟨n,by ring⟩
    · intro x _ y _ same; linarith
    · rintro _ ⟨n,rfl⟩; exact ⟨_,mem_range_self n,by ring⟩

theorem forward : carries source target := by
  have split : target = (rows ∪ Ioo (-3) (-1)) ∪ ({-3} ∪ marks) := by
    ext x
    simp only [target,extra,mem_union,mem_Ico,mem_Ioo,mem_singleton_iff]
    grind
  rw [split]
  apply join (-1) (fun _ hit => by linarith [below hit])
    (fun _ hit => by linarith [nonnegative hit]) _ shiftRows shiftMarks
  apply disjoint_left.mpr
  rintro x (row | middle) (equal | mark)
  · rw [mem_singleton_iff] at equal; linarith [below row]
  · linarith [below row,nonnegative mark]
  · rw [mem_singleton_iff] at equal; linarith [middle.1]
  · linarith [middle.2,nonnegative mark]

private theorem squeezeRows : carries rows (rows \ Ico (-5) (-4)) := by
  let rest := ⋃ n, piece (n+1)
  have lower {x : ℝ} (hit : x ∈ rest) : x < -7 := by
    obtain ⟨n,inside⟩ := mem_iUnion.mp hit
    simp only [piece,mem_Ioo,Nat.cast_add,Nat.cast_one] at inside
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have split : rows = rest ∪ Ioo (-6) (-4) := by
    ext x
    constructor
    · intro member
      obtain ⟨(_ | n),inside⟩ := mem_iUnion.mp member
      · right; simpa [piece] using inside
      · left; exact mem_iUnion.mpr ⟨n,inside⟩
    · rintro (member | member)
      · obtain ⟨n,hit⟩ := mem_iUnion.mp member
        exact mem_iUnion.mpr ⟨n+1,hit⟩
      · exact mem_iUnion.mpr ⟨0,by simpa [piece] using member⟩
  have targetSplit : rows \ Ico (-5) (-4) = rest ∪ Ioo (-6) (-5) := by
    rw [split]
    ext x
    have := @lower x
    simp only [mem_sdiff,mem_union,mem_Ioo,mem_Ico]
    grind
  rw [targetSplit,split]
  apply join (-6) (fun _ hit => by linarith [lower hit]) (fun _ hit => hit.1)
    (disjoint_left.mpr fun _ hit middle => by linarith [lower hit,middle.1])
    ⟨id,fun _ _ => continuousAt_id,bijOn_id _⟩
  refine ⟨fun x => x/2-3,fun _ _ => by fun_prop,?_,?_,?_⟩
  · intro x hit; constructor <;> linarith [hit.1,hit.2]
  · intro x _ y _ same; linarith
  · intro y hit; exact ⟨2*(y+3),by constructor <;> linarith [hit.1,hit.2],by ring⟩

theorem backward : carries target source := by
  have block : Ico (-5:ℝ) (-4) ⊆ rows := by
    intro x hit
    apply mem_iUnion.mpr
    exact ⟨0,by norm_num [piece]; constructor <;> linarith [hit.1,hit.2]⟩
  have shrink : carries extra (Ico (-5) (-4)) := by
    refine ⟨fun x => (x-7)/2,fun _ _ => by fun_prop,?_,?_,?_⟩
    · intro x hit; constructor <;> linarith [hit.1,hit.2]
    · intro x _ y _ same; linarith
    · intro y hit; exact ⟨2*y+7,by constructor <;> linarith [hit.1,hit.2],by ring⟩
  have negative := join (-4) (fun _ hit => below hit) (fun _ hit => by linarith [hit.1])
    (disjoint_left.mpr fun _ hit inside => hit.2 inside) squeezeRows shrink
  have reassembled : (rows \ Ico (-5) (-4)) ∪ Ico (-5) (-4) = rows := by
    ext x
    simp only [mem_sdiff,mem_union]
    have contains : x ∈ Ico (-5) (-4) → x ∈ rows := block
    tauto
  rw [reassembled] at negative
  refine join (-1) ?_ (fun _ hit => by linarith [nonnegative hit])
    (disjoint_left.mpr fun _ row mark => by linarith [below row,nonnegative mark])
    negative ⟨id,fun _ _ => continuousAt_id,bijOn_id _⟩
  rintro x (row | middle)
  · linarith [below row]
  · exact middle.2

theorem noChange : ¬ Homeomorphic source target := by
  rintro ⟨change⟩
  let endpoint : target := ⟨-3,.inl (.inr ⟨le_rfl,by norm_num⟩)⟩
  obtain ⟨x,hit⟩ := change.surjective endpoint
  have inRow : x.val ∈ rows := by
    rcases x.property with row | mark
    · exact row
    obtain ⟨U,opened,isolates⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      Nat.isClosedEmbedding_coe_real.isInducing.isDiscrete_range x.val mark
    have isolated : IsOpen ({x} : Set source) := by
      have identity : Subtype.val ⁻¹' (U ∩ Ioi (-1:ℝ)) = ({x} : Set source) := by
        ext y
        constructor
        · rintro ⟨member,positive⟩
          exact Subtype.ext (isolates.le ⟨member,y.property.resolve_left
            (fun row => by linarith [below row,show -1 < y.val from positive])⟩)
        · rintro rfl
          exact ⟨(isolates.ge rfl).1,show -1 < x.val by linarith [nonnegative mark]⟩
      rw [← identity]
      exact (opened.inter isOpen_Ioi).preimage continuous_subtype_val
    have isolatedEnd := change.isOpenMap _ isolated
    rw [image_singleton,hit] at isolatedEnd
    obtain ⟨V,openV,equal⟩ := isOpen_induced_iff.mp isolatedEnd
    have limit : (-3:ℝ) ∈ closure (Ioo (-3) (-1)) := by rw [closure_Ioo (by norm_num)]; norm_num
    obtain ⟨y,inV,between⟩ := mem_closure_iff.mp limit V openV (equal.ge (mem_singleton endpoint))
    let z : target := ⟨y,.inl (.inr ⟨between.1.le,between.2⟩)⟩
    exact (between.1.ne' (congrArg Subtype.val (show z = endpoint from equal.le inV))).elim
  obtain ⟨V,openV,equal⟩ := isOpen_induced_iff.mp
    ((isOpen_Ioi (a := (-4:ℝ))).preimage (continuous_subtype_val.comp change.continuous))
  have inV : x.val ∈ V := equal.ge (by change -4 < (change x).val; rw [hit]; norm_num [endpoint])
  have ordinary : IsOpen rows := isOpen_iUnion fun _ => isOpen_Ioo
  obtain ⟨a,b,inside,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((openV.inter ordinary).mem_nhds ⟨inV,inRow⟩)
  let chart := convexChart (convex_Ioo a b) isOpen_Ioo ⟨x.val,inside⟩
  let pt (t : ℝ) : source := ⟨(chart t).val,.inl (small (chart t).property).2⟩
  let f (t : ℝ) := (change (pt t)).val
  have regular : Continuous f := by unfold f pt; fun_prop
  have distinct : Function.Injective f := by
    intro s t same
    have pair : pt s = pt t := change.injective (Subtype.ext same)
    exact chart.injective (Subtype.ext (congrArg Subtype.val pair))
  have lower (t : ℝ) : -3 ≤ f t := by
    have bound : -4 < f t := equal.le (show (pt t).val ∈ V from (small (chart t).property).1)
    change -4 < (change (pt t)).val at bound
    rcases (change (pt t)).property with (row | middle) | mark
    · exact (bound.not_gt (below row)).elim
    · exact middle.1
    · exact le_trans (by norm_num) (nonnegative mark)
  obtain ⟨t,atPoint⟩ := chart.surjective ⟨x.val,inside⟩
  have atEnd : f t = -3 := by
    have same : pt t = x := Subtype.ext (congrArg Subtype.val atPoint)
    unfold f; rw [same,hit]; rfl
  rcases p087_l47 regular distinct with increasing | decreasing
  · exact (lower (t-1)).not_gt ((increasing (show t-1 < t by linarith)).trans_eq atEnd)
  · exact (lower (t+1)).not_gt ((decreasing (show t < t+1 by linarith)).trans_eq atEnd)

end IntervalRows

open IntervalRows in
theorem problem_5_1_206 : ∃ X Y : Set ℝ, ¬ Homeomorphic X Y ∧
    (∃ f : ℝ → ℝ, ContinuousOn f X ∧ BijOn f X Y) ∧
    (∃ g : ℝ → ℝ, ContinuousOn g Y ∧ BijOn g Y X) := by
  obtain ⟨f,first,maps⟩ := forward
  obtain ⟨g,second,returns⟩ := backward
  exact ⟨source,target,noChange,⟨f,fun x member => (first x member).continuousWithinAt,maps⟩,
    g,fun y member => (second y member).continuousWithinAt,returns⟩
abbrev MutualContinuousBijectionsWithoutHomeomorphism := problem_5_1_206

end Wilansky.TopologyForAnalysis.Chapter05
