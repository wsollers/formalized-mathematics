import Abbott.UnderstandingAnalysis.Chapter03.CompactExercises

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

noncomputable def SpacedPoint (n : ℕ) : ℝ := 2*(n:ℝ)
noncomputable def ShiftedPoint (n : ℕ) : ℝ := SpacedPoint n + 1/((n:ℝ)+1)

theorem SpacedClosed : IsClosed (range SpacedPoint) ∧ IsClosed (range ShiftedPoint) := by
  have h : Tendsto SpacedPoint atTop atTop := tendsto_atTop_mono
    (fun n => by unfold SpacedPoint; linarith [Nat.cast_nonneg (α := ℝ) n])
    tendsto_natCast_atTop_atTop
  exact ⟨EscapingClosed _ h,EscapingClosed _ (tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/((n:ℝ)+1))) h)⟩

theorem ShiftedDisjoint : Disjoint (range SpacedPoint) (range ShiftedPoint) := by
  apply disjoint_left.mpr
  rintro _ ⟨m,rfl⟩ ⟨n,h⟩
  unfold ShiftedPoint SpacedPoint at h
  rcases le_or_gt m n with hm|hm
  · linarith [show (m:ℝ) ≤ n by exact_mod_cast hm,show (0:ℝ)<1/((n:ℝ)+1) by positivity]
  · have h1 : (n:ℝ)+1 ≤ m := by exact_mod_cast hm
    have h2 : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_self (by norm_num) (by simp))
    linarith

theorem ShiftedGap : Tendsto (fun n => ShiftedPoint n-SpacedPoint n) atTop (𝓝 0) := by
  simp only [ShiftedPoint,add_sub_cancel_left]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem exercise_3_3_8_b : ∃ K L : Set ℝ, IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧
    IsGLB (image2 (fun x y => |x-y|) K L) 0 := by
  refine ⟨range ShiftedPoint,range SpacedPoint,SpacedClosed.2,SpacedClosed.1,ShiftedDisjoint.symm,?_,?_⟩
  · rintro _ ⟨x,_,y,_,rfl⟩
    exact abs_nonneg _
  · intro b hb
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds ShiftedGap.abs
      (Eventually.of_forall fun n => hb (show |ShiftedPoint n-SpacedPoint n| ∈
        image2 (fun x y => |x-y|) (range ShiftedPoint) (range SpacedPoint) from
        ⟨_,mem_range_self n,_,mem_range_self n,rfl⟩))
    simpa using h
abbrev ClosedDistanceZero := @exercise_3_3_8_b

theorem exercise_3_3_6_b : (∀ A B : Set ℝ, A.Finite → B.Finite → (image2 (· + ·) A B).Finite) ∧
    (∀ A B : Set ℝ, IsCompact A → IsCompact B → IsCompact (image2 (· + ·) A B)) ∧
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ ¬ IsClosed (image2 (· + ·) A B) := by
  refine ⟨fun _ _ ha hb => ha.image2 _ hb,?_,range ShiftedPoint,
    (fun x : ℝ => -x) ⁻¹' range SpacedPoint,SpacedClosed.2,SpacedClosed.1.preimage continuous_neg,?_⟩
  · intro A B ha hb
    rw [show image2 (· + ·) A B = (fun p : ℝ × ℝ => p.1 + p.2) '' (A ×ˢ B) by
      ext z
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩; exact ⟨x,hx,y,hy,rfl⟩]
    exact (ha.prod hb).image (continuous_fst.add continuous_snd)
  · intro hc
    have h := hc.mem_of_tendsto ShiftedGap (Eventually.of_forall fun n =>
      ⟨ShiftedPoint n,mem_range_self n,-SpacedPoint n,⟨n,by simp⟩,by ring⟩)
    obtain ⟨x,hx,y,hy,he⟩ := h
    exact disjoint_left.mp ShiftedDisjoint (show x ∈ range SpacedPoint by
      rw [show x = -y by linarith]; exact hy) hx
abbrev SumClassification := @exercise_3_3_6_b

end Abbott.UnderstandingAnalysis.Chapter03
