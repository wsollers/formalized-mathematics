import Bridger.RealAnalysisConstructive.Chapter04.Endpoints

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter
open scoped Topology

theorem p172_l39 (n : ℕ) : (4 ∣ n) → (2 ∣ n) := dvd_trans (by decide : 2 ∣ (4:ℕ))

def C1 (f : ℝ → ℝ) (a b : ℝ) := ∀ u v, u ≤ v → Icc u v ⊆ Ico a b → UC f (Icc u v)
def C2 (f : ℝ → ℝ) (a b : ℝ) := ∀ u v, u ≤ v → Icc u v ⊆ Icc a b → v < b → UC f (Icc u v)
def C3 (f : ℝ → ℝ) (a b : ℝ) := ∀ u v, a ≤ u → u ≤ v → v ≤ b → UC f (Ico u v)
def C4 (f : ℝ → ℝ) (a b : ℝ) := ∀ u v, Ico u v ⊆ Ico a b → UC f (Ico u v)
def C5 (f : ℝ → ℝ) (a b : ℝ) := UC f (Ico a b)
abbrev ClosedInsideOpen := @C1
abbrev ClosedBelowEndpoint := @C2
abbrev HalfOpenInsideClosed := @C3
abbrev HalfOpenInsideOpen := @C4
abbrev WholeHalfOpen := @C5
variable {a b : ℝ} {f : ℝ → ℝ}

theorem exercise_4_2_5_a (o : a < b) :
    (C1 f a b ↔ C2 f a b) ∧ (C3 f a b ↔ C5 f a b) ∧ (C4 f a b ↔ C5 f a b) ∧
      (C5 f a b → C1 f a b) := by
  refine ⟨⟨fun h u v i j k => h u v i (fun x t => ⟨(j t).1,t.2.trans_lt k⟩),
    fun h u v i j => h u v i (fun _ t => ⟨(j t).1,(j t).2.le⟩) (j ⟨i,le_rfl⟩).2⟩,
    ⟨fun h => h a b le_rfl o.le le_rfl,fun h _ _ i _ j => restrictUC h
      (fun _ t => ⟨i.trans t.1,t.2.trans_le j⟩)⟩,
    ⟨fun h => h a b Subset.rfl,fun h _ _ i => restrictUC h i⟩,
    fun h _ _ _ i => restrictUC h i⟩

theorem exercise_4_2_5_a_strict :
    C1 (fun x => 1/(-x)) (-1) 0 ∧ ¬ C5 (fun x => 1/(-x)) (-1) 0 := by
  constructor
  · intro u v i j
    have t : v < 0 := (j ⟨i,le_rfl⟩).2
    apply proposition_4_1_15_2 (by simpa using
      proposition_4_1_11_2 (example_4_1_10_id (Icc u v)) (-1))
    exact ⟨-v/2,by linarith,fun x k => by linarith [k.2,le_abs_self (-x)]⟩
  · intro h
    apply (p160_l41 one_pos).2.2
    simpa only [neg_neg] using reflectUC (T := Ioc 0 1) h
      (fun _ i => ⟨neg_le_neg i.2,neg_lt_zero.mpr i.1⟩)

def jump (x : ℝ) : ℝ := if x < 1 then 0 else 1
theorem exercise_4_2_5_b : C5 jump 0 1 ∧ ¬ UC jump (Icc 0 1) := by
  constructor
  · exact replaceUC (constantUC 0 _) (fun _ i => (if_pos i.2).symm)
  · apply p157_l26 one_pos
    intro d p
    let t := min 1 (d/2)
    have q : 0 < t := lt_min one_pos (half_pos p)
    have l : t < d := (min_le_right _ _).trans_lt (half_lt_self p)
    refine ⟨1,⟨zero_le_one,le_rfl⟩,1-t,⟨by linarith [show t ≤ 1 from min_le_left _ _],
      by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
    simp [jump,show 1-t < 1 by linarith]

theorem exercise_4_2_5_c (o : a < b) (h : C1 f a b) :
    UC f (Icc a b) ↔ Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  constructor
  · intro k
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro e p
    obtain ⟨d,q,r⟩ := remark_4_1_5 k p
    refine ⟨_,lt_min q (sub_pos.mpr o),fun x (i : x < b) t => ?_⟩
    rw [Real.dist_eq] at t ⊢
    exact r x ⟨by linarith [(abs_lt.mp (lt_min_iff.mp t).2).1],i.le⟩ b
      ⟨o.le,le_rfl⟩ (lt_min_iff.mp t).1
  · intro l
    have k := p171_l12 o (fun u v i j m => h u v j
      (fun _ s => ⟨i.trans s.1,s.2.trans_lt m⟩)) l
    intro e p
    obtain ⟨d,q,r⟩ := k e p
    obtain ⟨s,t,z⟩ := Metric.tendsto_nhdsWithin_nhds.mp l e p
    have aux (x) (i : x < b) (w : |x-b| < min d s) : |f x-f b| ≤ e := by
      rw [← Real.dist_eq]; exact (z i (by rw [Real.dist_eq]; exact (lt_min_iff.mp w).2)).le
    refine ⟨_,lt_min q t,fun x i y j w => ?_⟩
    rcases i.2.eq_or_lt with rfl|u <;> rcases j.2.eq_or_lt with v|v
    · simp [v,p.le]
    · rw [abs_sub_comm]; exact aux _ v (by rwa [abs_sub_comm])
    · subst y; exact aux _ u w
    · exact r _ ⟨i.1,u⟩ _ ⟨j.1,v⟩ (lt_min_iff.mp w).1

abbrev DivisibilityImplication := @p172_l39
abbrev SubintervalImplications := @exercise_4_2_5_a
abbrev StrictImplication := @exercise_4_2_5_a_strict
abbrev ArbitraryEndpointFailure := @exercise_4_2_5_b
abbrev MatchingEndpointCriterion := @exercise_4_2_5_c
end
end Bridger.RealAnalysisConstructive.Chapter04
