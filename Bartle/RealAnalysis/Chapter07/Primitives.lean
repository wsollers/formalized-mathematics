import Bartle.RealAnalysis.Chapter07.Discontinuities

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set Filter Topology Real
variable {a b x : ℝ}

abbrev folded (x : ℝ) := if 1 ≤ |x| then x else -x
abbrev foldedArea (x : ℝ) := |x^2-1|/2
theorem hint_7_3_3 (x : ℝ) (i : x ∉ ({-1,1} : Set ℝ)) :
    HasDerivAt foldedArea (folded x) x ∧ ContinuousAt folded x := by
  simp at i
  have N : |x| ≠ 1 := by simp [abs_eq (by norm_num : (0:ℝ) ≤ 1),i.1,i.2]
  have D := (p170_l55 x).sub_const 1
  rcases N.lt_or_gt with h|h
  · have n : x^2-1 < 0 := by nlinarith [abs_lt.mp h]
    refine ⟨?_,continuousAt_id.neg.congr ((continuous_abs.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ j => (if_neg j.not_ge).symm)⟩
    rw [folded,if_neg h.not_ge]
    convert ((hasDerivAt_abs_neg n).comp x D).div_const 2 using 1 <;> first | rfl | ring
  have n : 0 < x^2-1 := by nlinarith [sq_abs x]
  refine ⟨?_,continuousAt_id.congr ((continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ j => (if_pos j.le).symm)⟩
  rw [folded,if_pos h.le]
  convert ((hasDerivAt_abs_pos n).comp x D).div_const 2 using 1 <;> first | rfl | ring

theorem exercise_7_3_3 : HasR folded (-2) 3 (foldedArea 3-foldedArea (-2)) ∧
    foldedArea 3-foldedArea (-2) = 5/2 := by
  have n : ({-1,1} : Set ℝ).Finite := by simp
  refine ⟨theorem_7_3_1 (by norm_num) n (by unfold foldedArea; fun_prop)
    (fun x _ i => (hint_7_3_3 x i).1.hasDerivWithinAt)
    (exercise_7_2_15 (by norm_num) ⟨3,by norm_num,?_⟩ n
      (fun x _ i => (hint_7_3_3 x i).2.continuousWithinAt)),by norm_num [foldedArea]⟩
  intro x i; unfold folded; split <;> simp only [abs_neg,abs_le] <;> constructor <;> linarith [i.1,i.2]

abbrev absArea (x : ℝ) := if x < 0 then -x^2/2 else x^2/2
theorem hint_7_3_4 (x : ℝ) : HasDerivAt absArea |x| x := by
  have E : absArea = fun y : ℝ => y*|y|/2 := by
    ext y; by_cases h : y < 0
    · simp [absArea,h,abs_of_neg h]; ring
    simp [absArea,h,abs_of_nonneg (not_lt.mp h),sq]
  rw [E]; convert (exercise_6_1_8_c x).div_const 2 using 1 <;> first | rfl | ring
theorem exercise_7_3_4 (l : a < b) : HasR abs a b (absArea b-absArea a) :=
  noExceptions l continuous_abs.continuousOn fun x _ => (hint_7_3_4 x).hasDerivWithinAt

abbrev floorArea (x : ℝ) := J stepFloor 0 x
abbrev tile (n x : ℝ) := n*x-n*(n+1)/2
theorem floorR (l : a < b) : R stepFloor a b :=
  theorem_7_2_7 l (.inl fun _ _ _ _ h => Int.cast_le.mpr (Int.floor_mono h))

theorem floorPiece (n : ℕ) (i : x ∈ Icc (n:ℝ) (n+1)) : floorArea x = tile n x := by
  have B (m : ℕ) (y : ℝ) (j : y ∈ Icc (m:ℝ) (m+1)) :
      floorArea y = floorArea m+m*(y-m) := by
    rcases j.1.eq_or_lt with p|p
    · simp [← p]
    have E : HasR stepFloor m y (m*(y-m)) := by
      apply exercise_7_1_14 (example_7_1_3_a m m y)
      apply (finite_singleton y).subset
      rintro t ⟨k,h⟩
      by_contra n
      have z : ⌊t⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by
        push_cast; exact ⟨k.1,(k.2.lt_of_ne n).trans_le j.2⟩)
      simp [stepFloor,p136_l29,z] at h
    have h := exercise_7_3_6 (by linarith [j.1] : 0 < y) (floorR (by linarith [j.1]))
      (show (m:ℝ) ∈ Icc 0 y from ⟨by positivity,p.le⟩) (right_mem_Icc.mpr (by linarith [j.1]))
    unfold floorArea; linarith [HasR.val p E]
  have H (k : ℕ) : floorArea k = tile k k := by
    induction k with
    | zero => simp [floorArea,tile,J]
    | succ k ih =>
      push_cast; rw [B k _ (by simp),ih]; unfold tile; ring
  rw [B n _ i,H]; unfold tile; ring

theorem floorSlope (n : ℕ) (i : x ∈ Icc (n:ℝ) (n+1)) :
    HasDerivWithinAt floorArea (n:ℝ) (Icc n (n+1)) x := by
  have D : HasDerivAt (tile n) (n:ℝ) x := by
    simpa [tile] using ((hasDerivAt_id' x).const_mul (n:ℝ)).sub_const (n*(n+1:ℝ)/2)
  exact D.hasDerivWithinAt.congr_of_mem (fun y j => floorPiece n j) i

theorem exercise_7_3_8 :
    ContinuousOn floorArea (Ici 0) ∧
    (∀ x ∈ Ici (0:ℝ), ∀ d, HasDerivWithinAt floorArea d (Ici 0) x ↔
      (x = 0 ∨ x ≠ stepFloor x) ∧ d = stepFloor x) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → HasR stepFloor a b (floorArea b-floorArea a) := by
  have K (x : ℝ) (i : 0 ≤ x) : (⌊x⌋₊:ℝ) = stepFloor x := by
    exact natCast_floor_eq_intCast_floor i
  have localI (x : ℝ) : Icc 0 (x+1) ∈ 𝓝[Ici 0] x :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : x < x+1))
  refine ⟨fun x i => ?_,fun x i d => ?_,fun a b p l => ?_⟩
  · have p : 0 < x+1 := by linarith [show 0 ≤ x from i]
    exact ((theorem_7_3_4 p (floorR p)).1 x ⟨i,by linarith⟩).mono_of_mem_nhdsWithin (localI x)
  · have j : 0 ≤ x := i
    let n := ⌊x⌋₊
    have z : (n:ℝ) = stepFloor x := K x j
    have u : (n:ℝ) ≤ x := Nat.floor_le j
    have v : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
    have k := floorSlope n ⟨u,v.le⟩
    constructor
    · intro D
      have E := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by linarith : (n:ℝ) < n+1) x ⟨u,v.le⟩) (D.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by positivity : 0 ≤ (n:ℝ))))) k
      refine ⟨or_iff_not_imp_left.mpr fun h w => ?_,E.trans z⟩
      have Z : x = (n:ℝ) := w.trans z.symm
      obtain ⟨m,r⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by intro e; simp [e] at Z; contradiction)
      have t : x ∈ Icc (m:ℝ) (m+1) := by rw [Z,r]; simp
      have L := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by linarith : (m:ℝ) < m+1) x t) (D.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by positivity : 0 ≤ (m:ℝ))))) (floorSlope m t)
      rw [r] at E; push_cast at E; linarith
    rintro ⟨e,rfl⟩; rw [← z]
    apply k.mono_of_mem_nhdsWithin
    rcases e with rfl|e
    · simpa [n] using localI 0
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (u.lt_of_ne (by rw [z]; exact e.symm)) v)
  have B := p.trans_lt l
  rw [← show J stepFloor a b = floorArea b-floorArea a from
    exercise_7_3_6 B (floorR B) ⟨p,l.le⟩ (right_mem_Icc.mpr B.le)]
  exact value l (floorR l)

abbrev threeTrace (x : ℝ) := if x < 1 then x else if x < 2 then 1 else x
abbrev threeArea (x : ℝ) := if x < 1 then x^2/2 else if x < 2 then x-1/2 else x^2/2-1/2

theorem threeFormula (i : x ∈ Icc (0:ℝ) 3) : J threeTrace 0 x = threeArea x := by
  have A {t : ℝ} (p : 0 < t) (q : t ≤ 1) : HasR threeTrace 0 t (t^2/2) := by
    simpa using (example_7_3_2_a p).congr (g := threeTrace) (by
      intro y j; unfold threeTrace; split_ifs <;> simp_all [id] <;> linarith [j.2])
  have B {t : ℝ} (p : 1 < t) (q : t ≤ 2) : HasR threeTrace 0 t (t-1/2) := by
    have H : HasR threeTrace 1 t (1*(t-1)) := by
      apply exercise_7_1_14 (example_7_1_3_a 1 1 t)
      apply (finite_singleton 2).subset
      rintro y ⟨j,h⟩; unfold threeTrace at h; split_ifs at h <;> simp_all <;> linarith [j.1,j.2]
    convert joined zero_lt_one p (A zero_lt_one le_rfl) H using 1 <;> first | rfl | ring
  rcases i.1.eq_or_lt with u|u
  · simp [← u,J,threeArea]
  rcases lt_trichotomy x 1 with p|rfl|p
  · rw [HasR.val u (A u p.le),threeArea,if_pos p]
  · rw [HasR.val u (A u le_rfl)]; norm_num [threeArea]
  rcases lt_trichotomy x 2 with q|rfl|q
  · rw [HasR.val u (B p q.le),threeArea,if_neg p.not_gt,if_pos q]
  · rw [HasR.val u (B p le_rfl)]; norm_num [threeArea]
  have H := (example_7_3_2_a q).congr (g := threeTrace) (by
    intro y j; simp [threeTrace,show ¬y < 1 by linarith [j.1],j.1.not_gt])
  rw [HasR.val u (joined (by norm_num) q (B (by norm_num) le_rfl) H),
    threeArea,if_neg p.not_gt,if_neg q.not_gt]; ring

theorem exercise_7_3_12 (i : x ∈ Icc (0:ℝ) 3) (d : ℝ) :
    HasDerivWithinAt (J threeTrace 0) d (Icc 0 3) x ↔ x ≠ 2 ∧ d = threeTrace x := by
  have h : (0:ℝ) < 3 := by norm_num
  have r : R threeTrace 0 3 := theorem_7_2_7 h (.inl (by
    intro s _ t _ e; unfold threeTrace; split_ifs <;> linarith))
  have D (n : x ≠ 2) : HasDerivWithinAt (J threeTrace 0) (threeTrace x) (Icc 0 3) x := by
    apply theorem_7_3_5 h r i
    rcases n.lt_or_gt with u|u
    · apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.congr_of_eventuallyEq (continuousAt_id.min (continuousAt_const (y := (1:ℝ))))
      filter_upwards [gt_mem_nhds u] with y j
      simp [threeTrace,j,min_def]; split_ifs <;> linarith
    exact (continuousAt_id.congr_of_eventuallyEq ((lt_mem_nhds u).mono fun y j => by
      simp [threeTrace,show ¬ y < 1 by linarith,j.not_gt])).continuousWithinAt
  refine ⟨fun U => ?_,fun ⟨n,e⟩ => e.symm ▸ D n⟩
  have n : x ≠ 2 := by
    rintro rfl
    have L : HasDerivWithinAt (J threeTrace 0) 1 (Icc 1 2) 2 :=
      ((hasDerivAt_id' (2:ℝ)).sub_const (1/2)).hasDerivWithinAt.congr_of_mem (by
        intro y j; rw [threeFormula (by constructor <;> linarith [j.1,j.2])]
        unfold threeArea; split_ifs <;> first | rfl | nlinarith [j.1,j.2]) (by norm_num)
    have T : HasDerivWithinAt (J threeTrace 0) 2 (Icc 2 3) 2 := by
      have A := (((p170_l55 2).div_const 2).sub_const (1/2)).hasDerivWithinAt (s := Icc 2 3)
      change HasDerivWithinAt (fun t : ℝ => t^2/2-1/2) _ _ _ at A
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_div_cancel_left₀] at A
      exact A.congr_of_mem (by
        intro y j; rw [threeFormula ⟨by linarith [j.1],j.2⟩]
        simp [threeArea,show ¬ y < 1 by linarith [j.1],j.1.not_gt]) (by norm_num)
    have e := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by norm_num : (1:ℝ) < 2) _ (by norm_num)) (U.mono (Icc_subset_Icc (by norm_num) (by norm_num))) L
    have f := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by norm_num : (2:ℝ) < 3) _ (by norm_num)) (U.mono (Icc_subset_Icc (by norm_num) (by norm_num))) T
    linarith
  exact ⟨n,UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc h _ i) U (D n)⟩

abbrev FoldedParabolaIntegral := @exercise_7_3_3
abbrev IntegrateAbsoluteValue := @exercise_7_3_4
abbrev GreatestIntegerIntegral := @exercise_7_3_8
abbrev FloorAffinePieces := @floorPiece
abbrev ThreePiecePrimitiveDerivative := @exercise_7_3_12
abbrev ThreePieceAreaGraph := @threeFormula
abbrev FoldedParabolaExceptions := @hint_7_3_3
abbrev HalfSignedSquareDerivative := @hint_7_3_4

end
end Bartle.RealAnalysis.Chapter07
