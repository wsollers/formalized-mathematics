import Tao.Analysis1.Chapter11.Primitive

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter09 Chapter10
variable {I J : Set ℝ} {f F G : ℝ → ℝ} {a b x y t : ℝ}

theorem Antiderivative.cont (d : Antiderivative I f F) : ContinuousOn F I :=
  fun x m => (withinD (d x m)).continuousWithinAt

theorem Antiderivative.segment (d : Antiderivative I f F) (l : x < y) (s : Icc x y ⊆ I) :
    Antiderivative (Icc x y) f F :=
  fun z m => exercise_10_1_1 (d z (s m)) s m (closedCluster l m)

theorem Antiderivative.chord (d : Antiderivative I f F) (l : x < y) (s : Icc x y ⊆ I) :
    ∃ z ∈ Ioo x y, F y - F x = f z * (y-x) := by
  have u : Ioo x y ⊆ I := Ioo_subset_Icc_self.trans s
  have r (z) (m : z ∈ Ioo x y) := exercise_10_1_1 (d z (u m)) u m (openCluster m)
  obtain ⟨z,m,h⟩ := corollary_10_2_9 l (d.cont.mono s) (fun z k _ => ⟨_,r z k⟩)
  exact ⟨z,m,(div_eq_iff (sub_ne_zero.mpr l.ne')).mp (corollary_9_3_13 h.2 (r z m).2)⟩

theorem hullInside (j : Box J) (n : J.Nonempty) (s : J ⊆ Icc a b) :
    Icc (sInf J) (sSup J) ⊆ Icc a b :=
  Icc_subset_Icc (le_csInf n fun _ m => (s m).1) (csSup_le n fun _ m => (s m).2)

theorem p316_l11 (d : Antiderivative (Icc a b) f F) (h : Bound (Icc a b) f)
    (j : Box J) (s : J ⊆ Icc a b) :
    lowCell f J * inc id J ≤ inc F J ∧ inc F J ≤ highCell f J * inc id J := by
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  have e := exercise_11_1_1_hint j n
  rcases e.1.eq_or_lt with k|k
  · simp [inc,definition_11_8_1,k]
  obtain ⟨x,m,u⟩ := d.chord k (hullInside j n s)
  have b' := h.sub s
  have t : f x ∈ f '' J := mem_image_of_mem _ (e.2.1 m)
  rw [e.value,e.value,u]
  exact ⟨mul_le_mul_of_nonneg_right (csInf_le b'.lo t) (sub_nonneg.mpr k.le),
    mul_le_mul_of_nonneg_right (le_csSup b'.hi t) (sub_nonneg.mpr k.le)⟩
abbrev ChordBetweenCellRectangles := @p316_l11

theorem p315_l25 (d : Antiderivative (Icc a b) f F) (h : Bound (Icc a b) f)
    {P : Finset (Set ℝ)} (p : Part (Icc a b) P) :
    weighted id P (lowCell f) ≤ inc F (Icc a b) ∧ inc F (Icc a b) ≤ weighted id P (highCell f) := by
  rw [weighted_all,weighted_all,lemma_11_8_4 p F]
  exact ⟨Finset.sum_le_sum fun J j => (p316_l11 d h (p.cell J j) (p.sub J j)).1,
    Finset.sum_le_sum fun J j => (p316_l11 d h (p.cell J j) (p.sub J j)).2⟩
abbrev TrapChangeBetweenSums := @p315_l25

theorem theorem_11_9_4 (k : a < b) (h : RI (Icc a b) f t)
    (d : Antiderivative (Icc a b) f F) : t = F b - F a := by
  rw [← (edgeCC k.le).value F]
  obtain ⟨l,r,_⟩ := envelopes h.box h.pos h.bound
  apply le_antisymm
  · rw [← h.low]; apply l.2
    rintro _ ⟨g,⟨P,p,u⟩,e,rfl⟩
    exact ((lemma_11_3_11 p h.bound u).2 e).trans (p315_l25 d h.bound p).1
  rw [← h.high]; apply r.2
  rintro _ ⟨g,⟨P,p,u⟩,e,rfl⟩
  exact (p315_l25 d h.bound p).2.trans ((lemma_11_3_11 p h.bound u).1 e)
abbrev IntegrateDerivative := @theorem_11_9_4

theorem endDifference (k : a ≤ b) (h : RI (Icc a b) f t)
    (d : Antiderivative (Icc a b) f F) : t = F b-F a := by
  rcases k.eq_or_lt with rfl|k
  · rw [Icc_self] at h; rw [sub_self]; exact h.unique (remark_11_3_8 subsingleton_singleton _)
  exact theorem_11_9_4 k h d

theorem diffPrimitive (d : Antiderivative I f F) (e : Antiderivative I f G) :
    Antiderivative I (fun _ => 0) (F-G) := by
  intro x m
  simpa only [sub_self,Pi.sub_def] using theorem_10_1_13_f (d x m) (e x m)

theorem exercise_11_9_2_hint_mvt (i : Box I) (d : Antiderivative I f F) (e : Antiderivative I f G)
    (m : x ∈ I) (n : y ∈ I) (k : x < y) : F y-G y = F x-G x := by
  obtain ⟨_,_,u⟩ := (diffPrimitive d e).chord k (i.mid.out m n)
  exact sub_eq_zero.mp (by simpa using u : (F y-G y)-(F x-G x) = 0)
abbrev DifferenceConstantByMeanValue := @exercise_11_9_2_hint_mvt

theorem exercise_11_9_2_hint_ftc (i : Box I) (d : Antiderivative I f F) (e : Antiderivative I f G)
    (m : x ∈ I) (n : y ∈ I) (k : x < y) : F y-G y = F x-G x := by
  have u := theorem_11_9_4 k (Has.zero (positiveId _) boxCC (f := fun _ => 0) (by simp))
    ((diffPrimitive d e).segment k (i.mid.out m n))
  exact sub_eq_zero.mp u.symm
abbrev IntegrateOnlyZeroDerivative := @exercise_11_9_2_hint_ftc

theorem lemma_11_9_5 (i : Box I) (d : Antiderivative I f F) (e : Antiderivative I f G) :
    ∃ C : ℝ, ∀ x ∈ I, F x = G x + C := by
  rcases I.eq_empty_or_nonempty with rfl|⟨y,n⟩
  · exact ⟨0,by simp⟩
  refine ⟨F y-G y,fun x m => ?_⟩
  rcases lt_trichotomy x y with t|rfl|t
  · linarith [exercise_11_9_2_hint_mvt i d e m n t]
  · ring
  linarith [exercise_11_9_2_hint_mvt i d e n m t]
abbrev PrimitiveAmbiguity := @lemma_11_9_5
abbrev exercise_11_9_2 := @lemma_11_9_5
abbrev ConstantOfIntegrationProof := @exercise_11_9_2

end Tao.Analysis1.Chapter11
