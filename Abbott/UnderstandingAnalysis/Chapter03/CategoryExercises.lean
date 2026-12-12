import Abbott.UnderstandingAnalysis.Chapter03.PerfectSets

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem RationalNegation (x : ℝ) : -x ∈ RationalPoints ↔ x ∈ RationalPoints := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨-q,by rw [Rat.cast_neg,hq,neg_neg]⟩
  · rintro ⟨q,rfl⟩
    exact ⟨-q,by simp⟩

theorem RationalHalfNotDelta (A : Set ℝ) (h : IsGδ A)
    (he : ∀ x > 0, x ∈ A ↔ x ∈ RationalPoints) : False := by
  let B := A ∩ Ioi 0
  have hb : IsGδ B := h.inter isOpen_Ioi.isGδ
  apply exercise_3_5_6.2
  have eq : RationalPoints = B ∪ ((fun x : ℝ => -x) ⁻¹' B) ∪ {0} := by
    ext x
    simp only [B,mem_union,mem_preimage,mem_inter_iff,mem_Ioi,mem_singleton_iff]
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · simp [hx.ne,hx.not_gt,neg_pos.mpr hx,he _ (neg_pos.mpr hx)]
      exact (RationalNegation x).symm
    · simp [RationalPoints]
    · simp [hx.ne',hx,he _ hx,not_lt_of_ge (neg_nonpos.mpr hx.le)]
  rw [eq]
  exact (hb.union (hb.preimage continuous_neg)).union isClosed_singleton.isGδ

theorem exercise_3_5_7 : ∃ A : Set ℝ, ¬ FSigma A ∧ ¬ IsGδ A := by
  let A := {x : ℝ | (0 < x ∧ x ∈ RationalPoints) ∨ (x < 0 ∧ x ∉ RationalPoints)}
  refine ⟨A,fun h => RationalHalfNotDelta _ (IsGδ.preimage continuous_neg h) ?_,
    fun h => RationalHalfNotDelta _ h ?_⟩
  · intro x hx
    change -x ∉ A ↔ _
    simp [A,neg_neg_iff_pos.mpr hx,not_lt_of_ge (neg_nonpos.mpr hx.le)]
    exact RationalNegation x
  · intro x hx
    simp [A,hx,hx.not_gt]
abbrev NeitherSigmaNorDelta := @exercise_3_5_7

theorem ClosedSubinterval (U : Set ℝ) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ U := by
  obtain ⟨x,y,hxy,hs⟩ := ho.exists_Ioo_subset hn
  obtain ⟨a,hxa,hay⟩ := exists_between hxy
  obtain ⟨b,hab,hby⟩ := exists_between hay
  exact ⟨a,b,hab,fun _ h => hs ⟨hxa.trans_le h.1,lt_of_le_of_lt h.2 hby⟩⟩

theorem exercise_3_5_4 (G : ℕ → Set ℝ) (ho : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) :
    ∃ a b : ℕ → ℝ, (∀ n, a n < b n ∧ Icc (a n) (b n) ⊆ G n) ∧
      Antitone (fun n => Icc (a n) (b n)) ∧ (⋂ n, G n).Nonempty := by
  let D := {p : ℝ × ℝ // p.1 < p.2}
  have step (n : ℕ) (p : D) : ∃ q : D, Icc q.val.1 q.val.2 ⊆ Ioo p.val.1 p.val.2 ∩ G n := by
    obtain ⟨a,b,h,hs⟩ := ClosedSubinterval _ (isOpen_Ioo.inter (ho n))
      ((hd n).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr p.property))
    exact ⟨⟨(a,b),h⟩,hs⟩
  choose f hf using step
  let v : ℕ → D := Nat.rec (motive := fun _ => D) ⟨(0,1),zero_lt_one⟩ f
  let K := fun n : ℕ => Icc (v (n+1)).val.1 (v (n+1)).val.2
  have hs (n) : K n ⊆ G n := (hf n (v n)).trans inter_subset_right
  have hm : Antitone K := antitone_nat_of_succ_le fun n =>
    (hf (n+1) (v (n+1))).trans (inter_subset_left.trans Ioo_subset_Icc_self)
  exact ⟨_,_,fun n => ⟨(v (n+1)).property,hs n⟩,hm,
    (theorem_3_3_5 K hm (fun n => nonempty_Icc.mpr (v (n+1)).property.le)
      (fun _ => isCompact_Icc)).mono (iInter_mono hs)⟩
abbrev NestedDenseOpenIntervals := @exercise_3_5_4

def Dividers (A : Set ℝ) :=
  {x : ℝ | (¬ (A ∩ Iio x).Countable) ∧ ¬ (A ∩ Ioi x).Countable}

theorem ThinRays (A : Set ℝ) (U : ℚ → Set ℝ) :
    (⋃ q : {q : ℚ // (A ∩ U q).Countable}, A ∩ U q.val).Countable :=
  countable_iUnion fun q => q.property

theorem exercise_3_2_12 (A : Set ℝ) (h : ¬ A.Countable) : (Dividers A).Nonempty ∧ IsOpen (Dividers A) := by
  let L := ⋃ q : {q : ℚ // (A ∩ Iio (q:ℝ)).Countable}, A ∩ Iio (q.val:ℝ)
  let R := ⋃ q : {q : ℚ // (A ∩ Ioi (q:ℝ)).Countable}, A ∩ Ioi (q.val:ℝ)
  have hc : (L ∪ R).Countable := (ThinRays A (fun q => Iio (q:ℝ))).union
    (ThinRays A (fun q => Ioi (q:ℝ)))
  constructor
  · have hn : (A \ (L ∪ R)).Nontrivial := by
      by_contra! hh
      exact h ((hh.countable.union hc).mono (by grind))
    obtain ⟨x,hx,y,hy,hxy⟩ := hn.exists_lt
    obtain ⟨z,hxz,hzy⟩ := exists_between hxy
    refine ⟨z,?_,?_⟩
    · intro hh
      obtain ⟨q,hxq,hqz⟩ := exists_rat_btwn hxz
      exact hx.2 (Or.inl (mem_iUnion.mpr ⟨⟨q,hh.mono (inter_subset_inter_right _ (Iio_subset_Iio hqz.le))⟩,hx.1,hxq⟩))
    · intro hh
      obtain ⟨q,hzq,hqy⟩ := exists_rat_btwn hzy
      exact hy.2 (Or.inr (mem_iUnion.mpr ⟨⟨q,hh.mono (inter_subset_inter_right _ (Ioi_subset_Ioi hzq.le))⟩,hy.1,hqy⟩))
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hl,hr⟩
    have h1 : ∃ a < x, ¬ (A ∩ Iio a).Countable := by
      by_contra! hh
      apply hl
      apply (show L.Countable from ThinRays A (fun q => Iio (q:ℝ))).mono
      rintro y ⟨hy,hyx⟩
      obtain ⟨q,hyq,hqx⟩ := exists_rat_btwn (show y < x from hyx)
      exact mem_iUnion.mpr ⟨⟨q,hh _ hqx⟩,hy,hyq⟩
    have h2 : ∃ b > x, ¬ (A ∩ Ioi b).Countable := by
      by_contra! hh
      apply hr
      apply (show R.Countable from ThinRays A (fun q => Ioi (q:ℝ))).mono
      rintro y ⟨hy,hxy⟩
      obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn (show x < y from hxy)
      exact mem_iUnion.mpr ⟨⟨q,hh _ hxq⟩,hy,hqy⟩
    obtain ⟨a,ha,ha'⟩ := h1
    obtain ⟨b,hb,hb'⟩ := h2
    exact mem_of_superset (Ioo_mem_nhds ha hb) fun y hy =>
      ⟨fun hc => ha' (hc.mono (inter_subset_inter_right _ (Iio_subset_Iio hy.1.le))),
       fun hc => hb' (hc.mono (inter_subset_inter_right _ (Ioi_subset_Ioi hy.2.le)))⟩
abbrev UncountableDividers := @exercise_3_2_12

end Abbott.UnderstandingAnalysis.Chapter03
