import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Reflection

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Complex Chapter03
variable {x y z p : ℂ}

-- Every cut joins the opposite vertex to a point on the base.
inductive Slices : Set ℂ → Prop
  | upper {x y z : ℂ} : x.im = 0 → Triangle x y z ⊆ {w | 0 ≤ w.im} → Slices (Triangle x y z)
  | lower {x y z : ℂ} : x.im = 0 → Triangle x y z ⊆ {w | w.im ≤ 0} → Slices (Triangle x y z)
  | cut {x y z p : ℂ} : p ∈ segment ℝ y z → p.im = 0 →
      Triangle x y z = Triangle x y p ∪ Triangle x p z →
      Slices (Triangle x y p) → Slices (Triangle x p z) → Slices (Triangle x y z)

lemma cutBase (h : p ∈ segment ℝ y z) :
    Triangle x y z = Triangle x y p ∪ Triangle x p z := by
  have e : segment ℝ y z = segment ℝ y p ∪ segment ℝ p z := by
    have a := left_mem_segment ℝ y z
    have b := right_mem_segment ℝ y z
    have c := convex_segment (𝕜 := ℝ) y z
    refine Subset.antisymm ?_ (union_subset (c.segment_subset a h) (c.segment_subset h b))
    apply (openSegment_subset_iff_segment_subset
      (.inl (left_mem_segment ℝ y p)) (.inr (right_mem_segment ℝ p z))).mp
    rw [segment_eq_image_lineMap] at h
    intro w hw
    rcases openSegment_subset_union y z (image_subset_range _ _ h) hw with rfl|l|r
    · exact .inl (right_mem_segment _ _ _)
    · exact .inl (openSegment_subset_segment _ _ _ l)
    exact .inr (openSegment_subset_segment _ _ _ r)
  have join (a b : ℂ) : Triangle x a b = convexJoin ℝ {x} (segment ℝ a b) := by
    unfold Triangle p062_l38
    rw [convexHull_insert (show ({a,b} : Set ℂ).Nonempty by simp),convexHull_pair]
  rw [join,join,join,e,convexJoin_union_right]

lemma hitAxis (h : y.im ≤ 0) (k : 0 ≤ z.im) : ∃ p ∈ segment ℝ y z, p.im = 0 :=
  (convex_segment (𝕜 := ℝ) y z).isPreconnected.intermediate_value
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) continuous_im.continuousOn ⟨h,k⟩

lemma rotate (x y z : ℂ) : Triangle x y z = Triangle y z x := by
  unfold Triangle p062_l38
  congr 1
  ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto

lemma realVertex (h : x.im = 0) : Slices (Triangle x y z) := by
  have lo (a b : ℂ) (u : a.im ≤ 0) (v : b.im ≤ 0) : Slices (Triangle x a b) :=
    .lower h ((p063_l07 x a b).2 ⟨convex_halfSpace_le imCLM.toLinearMap.isLinear 0,h.le,u,v⟩)
  have hi (a b : ℂ) (u : 0 ≤ a.im) (v : 0 ≤ b.im) : Slices (Triangle x a b) :=
    .upper h ((p063_l07 x a b).2 ⟨convex_halfSpace_ge imCLM.toLinearMap.isLinear 0,h.ge,u,v⟩)
  rcases le_total y.im 0 with a|a <;> rcases le_total z.im 0 with b|b
  · exact lo _ _ a b
  · obtain ⟨p,t,e⟩ := hitAxis a b
    exact .cut t e (cutBase t) (lo _ _ a e.le) (hi _ _ e.ge b)
  · obtain ⟨p,t,e⟩ := hitAxis b a
    rw [segment_symm] at t
    exact .cut t e (cutBase t) (hi _ _ a e.ge) (lo _ _ e.le b)
  exact hi _ _ a b

lemma oppositeVertices (a : y.im ≤ 0) (b : 0 ≤ z.im) : Slices (Triangle x y z) := by
  obtain ⟨p,t,e⟩ := hitAxis a b
  refine .cut t e (cutBase t) ?_ ?_
  · rw [← rotate p]; exact realVertex e
  rw [rotate]; exact realVertex e

theorem p221_l15 (h : ∃ w ∈ Triangle x y z, w.im = 0) : Slices (Triangle x y z) := by
  obtain ⟨w,hw,r⟩ := h
  have swap (a b c : ℂ) : Triangle a b c = Triangle a c b := by
    unfold Triangle p062_l38; rw [pair_comm b c]
  have mixed (a b c : ℂ) (e : Triangle x y z = Triangle a b c)
      (l : b.im ≤ 0) (k : 0 ≤ c.im) : Slices (Triangle x y z) :=
    e.symm ▸ oppositeVertices l k
  rcases lt_trichotomy x.im 0 with a|a|a
  · by_cases b : 0 ≤ y.im
    · exact mixed z x y (rotate z x y).symm a.le b
    by_cases c : 0 ≤ z.im
    · exact mixed y x z ((rotate x y z).trans (swap y z x)) a.le c
    have t : Triangle x y z ⊆ {w | w.im < 0} :=
      (p063_l07 x y z).2 ⟨convex_halfSpace_lt imCLM.toLinearMap.isLinear 0,
        a,lt_of_not_ge b,lt_of_not_ge c⟩
    exact ((show w.im < 0 from t hw).ne r).elim
  · exact realVertex a
  by_cases b : y.im ≤ 0
  · exact mixed z y x ((rotate z x y).symm.trans (swap z x y)) b a.le
  by_cases c : z.im ≤ 0
  · exact mixed y z x (rotate x y z) c a.le
  have t : Triangle x y z ⊆ {w | 0 < w.im} :=
    (p063_l07 x y z).2 ⟨convex_halfSpace_gt imCLM.toLinearMap.isLinear 0,
      a,lt_of_not_ge b,lt_of_not_ge c⟩
  exact ((show 0 < w.im from t hw).ne' r).elim
abbrev CutTrianglesAtRealAxis := @p221_l15

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
