import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequences
import Bruckner.ElementaryRealAnalysis.Chapter05.Darboux

/-! Exercises 5.8.3–5. The alternative proofs use neither the partition
argument nor the intermediate value theorem. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {a b c : ℝ} {f : ℝ → ℝ}

private theorem oppositePair (hne : ∀ x ∈ Icc a b, f x ≠ c)
    (hfail : ¬ ((∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c))) :
    ∃ x y : ℝ, x ∈ Icc a b ∧ y ∈ Icc a b ∧ c < f x ∧ f y < c := by
  obtain ⟨hl, hu⟩ := not_or.mp hfail
  push Not at hl
  push Not at hu
  obtain ⟨y, hy, hfy⟩ := hl
  obtain ⟨x, hx, hfx⟩ := hu
  exact ⟨x, y, hx, hy, hfx.lt_of_ne (hne x hx).symm, hfy.lt_of_ne (hne y hy)⟩

/- A positive separation is impossible: bisect a pair less than twice
the infimum apart. This argument does not require continuity. -/
private theorem closeOppositePair (hne : ∀ x ∈ Icc a b, f x ≠ c)
    (hfail : ¬ ((∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x y : ℝ, x ∈ Icc a b ∧ y ∈ Icc a b ∧ c < f x ∧ f y < c ∧ |x - y| < ε := by
  let D := {d : ℝ | ∃ x y : ℝ, x ∈ Icc a b ∧ y ∈ Icc a b ∧ c < f x ∧ f y < c ∧ d = |x - y|}
  obtain ⟨u, v, hu, hv, hfu, hfv⟩ := oppositePair hne hfail
  have hD : D.Nonempty := ⟨_, u, v, hu, hv, hfu, hfv, rfl⟩
  by_contra hnone
  have hlower : ∀ d ∈ D, ε ≤ d := by
    rintro _ ⟨x, y, hx, hy, hfx, hfy, rfl⟩
    exact le_of_not_gt fun h => hnone ⟨x, y, hx, hy, hfx, hfy, h⟩
  have hb : BddBelow D := ⟨ε, fun d hd => hlower d hd⟩
  have hpos : 0 < sInf D := hε.trans_le (le_csInf hD hlower)
  obtain ⟨_, ⟨x, y, hx, hy, hfx, hfy, rfl⟩, hsmall⟩ :=
    exists_lt_of_csInf_lt hD (show sInf D < 2 * sInf D by linarith)
  let z := (x + y) / 2
  have hz : z ∈ Icc a b :=
    ⟨by dsimp [z]; linarith [hx.1, hy.1], by dsimp [z]; linarith [hx.2, hy.2]⟩
  obtain ⟨hl, hr⟩ := abs_lt.mp hsmall
  rcases lt_or_gt_of_ne (hne z hz) with h | h
  · have hd : |x - z| ∈ D := ⟨x, z, hx, hz, hfx, h, rfl⟩
    apply (csInf_le hb hd).not_gt
    dsimp [z]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hd : |z - y| ∈ D := ⟨z, y, hz, hy, h, hfy, rfl⟩
    apply (csInf_le hb hd).not_gt
    dsimp [z]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem note_5_8_3 (hne : ∀ x ∈ Icc a b, f x ≠ c)
    (hfail : ¬ ((∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c))) :
    ∃ x y : ℕ → ℝ, ∀ n, x n ∈ Icc a b ∧ y n ∈ Icc a b ∧
      c < f (x n) ∧ f (y n) < c ∧ |x n - y n| < 1 / ((n : ℝ) + 1) := by
  choose x y h using fun n : ℕ => closeOppositePair hne hfail (1 / ((n : ℝ) + 1))
    (by positivity)
  exact ⟨x, y, h⟩

abbrev OppositeSideSequencesWithVanishingSeparation := @note_5_8_3

theorem exercise_5_8_3 (hf : ContinuousOn f (Icc a b)) (hne : ∀ x ∈ Icc a b, f x ≠ c) :
    (∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c) := by
  by_contra hfail
  obtain ⟨x, y, h⟩ := note_5_8_3 hne hfail
  have hs := (Chapter04.theorem_4_21 (Icc a b)).mp ⟨isClosed_Icc, Metric.isBounded_Icc a b⟩
  obtain ⟨z, hz, k, hk, hx⟩ := @hs x (fun n => (h n).1)
  have hd : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) :=
    squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1))
      (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using (h n).2.2.2.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (y ∘ k) atTop (𝓝 z) := hx.congr_dist (hd.comp hk.tendsto_atTop)
  have hfx := (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hx, Eventually.of_forall (fun n => (h (k n)).1)⟩)
  have hfy := (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hy, Eventually.of_forall (fun n => (h (k n)).2.1)⟩)
  apply hne z hz
  exact le_antisymm (le_of_tendsto hfy (Eventually.of_forall fun n => (h (k n)).2.2.2.1.le))
    (ge_of_tendsto hfx (Eventually.of_forall fun n => (h (k n)).2.2.1.le))

abbrev AvoidedLevelByBolzanoWeierstrass := @exercise_5_8_3

private theorem uniformRadiusOnFiniteFamily (D : Set (Set ℝ)) (hD : D.Finite)
    (h : ∀ U ∈ D, ∃ r > 0, ∀ x ∈ U ∩ Icc a b, c < f x →
      ∀ y ∈ Icc a b, |x - y| < r → c < f y) :
    ∃ r > 0, ∀ U ∈ D, ∀ x ∈ U ∩ Icc a b, c < f x →
      ∀ y ∈ Icc a b, |x - y| < r → c < f y := by
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun _ hu => (notMem_empty _ hu).elim⟩
  | @insert U D _ _ ih =>
    obtain ⟨r, hr, hU⟩ := h U (mem_insert _ _)
    obtain ⟨s, hs, hrest⟩ := ih fun V hv => h V (mem_insert_of_mem _ hv)
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro V hv x hx hfx y hy hxy
    rcases mem_insert_iff.mp hv with rfl | hv
    · exact hU x hx hfx y hy (hxy.trans_le (min_le_left _ _))
    · exact hrest V hv x hx hfx y hy (hxy.trans_le (min_le_right _ _))

theorem exercise_5_8_4 (hf : ContinuousOn f (Icc a b)) (hne : ∀ x ∈ Icc a b, f x ≠ c) :
    (∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c) := by
  by_contra hfail
  let C := {U : Set ℝ | IsOpen U ∧ U.OrdConnected ∧ U.Nonempty ∧
    ∃ r > 0, ∀ x ∈ U ∩ Icc a b, c < f x → ∀ y ∈ Icc a b, |x - y| < r → c < f y}
  have hC : Chapter04.OpenIntervalCover (Icc a b) C := by
    refine ⟨fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    intro z hz
    obtain ⟨r, hr, hside⟩ := note_5_8_4 hf hz (hne z hz)
    let U := Ioo (z - r / 2) (z + r / 2)
    have hzu : z ∈ U := ⟨by linarith, by linarith⟩
    refine mem_sUnion.mpr ⟨U, ⟨isOpen_Ioo, ordConnected_Ioo, ⟨z, hzu⟩, r / 2,
      half_pos hr, ?_⟩, hzu⟩
    intro x hx hfx y hy hxy
    obtain ⟨hl, hu⟩ := abs_lt.mp hxy
    rcases hside with h | h
    · exact h y ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hy⟩
    · exact (hfx.not_ge (h x ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩).le).elim
  have hhb := (Chapter04.theorem_4_33 (Icc a b)).mpr ⟨isClosed_Icc, Metric.isBounded_Icc a b⟩
  obtain ⟨D, hsub, hfin, hcov⟩ := hhb C hC
  obtain ⟨r, hr, hclose⟩ := uniformRadiusOnFiniteFamily (a := a) (b := b) (f := f)
    (c := c) D hfin (fun _ hu => (hsub hu).2.2.2)
  obtain ⟨x, y, hx, hy, hfx, hfy, hxy⟩ := closeOppositePair hne hfail r hr
  obtain ⟨U, hu, hxu⟩ := mem_sUnion.mp (hcov hx)
  exact hfy.not_ge (hclose U hu x ⟨hxu, hx⟩ hfx y hy hxy).le

abbrev AvoidedLevelByHeineBorel := @exercise_5_8_4

theorem note_5_8_5 {z : ℝ} (hf : ContinuousOn f (Icc a b)) (hz : z ∈ Icc a b) (c : ℝ) :
    (a < z → c < f z → ∃ δ > 0, Icc (z - δ) z ⊆ Icc a b ∧ ∀ t ∈ Icc (z - δ) z, c < f t) ∧
    (z < b → f z < c → ∃ δ > 0, Icc z (z + δ) ⊆ Icc a b ∧ ∀ t ∈ Icc z (z + δ), f t < c) := by
  constructor
  · intro haz hgt
    obtain ⟨r, hr, _, h, _⟩ := p351_l06 hf hz hgt.ne'
    let δ := min (z - a) (r / 2)
    have hδ : 0 < δ := lt_min (sub_pos.mpr haz) (half_pos hr)
    have hl : δ ≤ z - a := min_le_left _ _
    have hu : δ ≤ r / 2 := min_le_right _ _
    have hs : Icc (z - δ) z ⊆ Icc a b := Icc_subset_Icc (by linarith) hz.2
    refine ⟨δ, hδ, hs, fun t ht => h hgt t ?_⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs ht⟩
  · intro hzb hlt
    obtain ⟨r, hr, _, _, h⟩ := p351_l06 hf hz hlt.ne
    let δ := min (b - z) (r / 2)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hzb) (half_pos hr)
    have hl : δ ≤ b - z := min_le_left _ _
    have hu : δ ≤ r / 2 := min_le_right _ _
    have hs : Icc z (z + δ) ⊆ Icc a b := Icc_subset_Icc hz.1 (by linarith)
    refine ⟨δ, hδ, hs, fun t ht => h hlt t ?_⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs ht⟩

abbrev OneSidedIntervalsAtCandidateLastPoint := @note_5_8_5

theorem exercise_5_8_5 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < c) (hb : c < f b) :
    let z := sSup {x ∈ Icc a b | f x ≤ c}
    z ∈ Icc a b ∧ f z = c := by
  let A := {x ∈ Icc a b | f x ≤ c}
  let z := sSup A
  have ha' : a ∈ A := ⟨left_mem_Icc.mpr hab, ha.le⟩
  have hn : A.Nonempty := ⟨a, ha'⟩
  have hu : BddAbove A := ⟨b, fun _ hx => hx.1.2⟩
  have hz : z ∈ Icc a b := ⟨le_csSup hu ha', csSup_le hn fun _ hx => hx.1.2⟩
  refine ⟨hz, ?_⟩
  change f z = c
  obtain ⟨hl, hr⟩ := note_5_8_5 hf hz c
  rcases lt_trichotomy (f z) c with hlt | he | hgt
  · have hzb : z < b := hz.2.lt_of_ne (ne_of_apply_ne f (hlt.trans hb).ne)
    obtain ⟨δ, hδ, hs, h⟩ := hr hzb hlt
    have ht := right_mem_Icc.mpr (le_add_of_nonneg_right hδ.le : z ≤ z + δ)
    have hmem : z + δ ∈ A := ⟨hs ht, (h _ ht).le⟩
    exact ((lt_add_of_pos_right z hδ).not_ge (le_csSup hu hmem)).elim
  · exact he
  · have haz : a < z := hz.1.lt_of_ne (ne_of_apply_ne f (ha.trans hgt).ne)
    obtain ⟨δ, hδ, _, h⟩ := hl haz hgt
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self z hδ)
    exact ((h t ⟨ht'.le, le_csSup hu ht⟩).not_ge ht.2).elim

abbrev LastPointBelowLevel := @exercise_5_8_5

theorem exercise_5_8_5_conclusion (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Icc a b, f x ≠ c) :
    (∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c) := by
  by_contra hfail
  obtain ⟨x, y, hx, hy, hfx, hfy⟩ := oppositePair hne hfail
  rcases le_total y x with hyx | hxy
  · have hs : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    obtain ⟨hz, he⟩ := exercise_5_8_5 hyx (hf.mono hs) hfy hfx
    exact hne _ (hs hz) he
  · have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨hz, he⟩ := exercise_5_8_5 (f := fun t => -f t) hxy (hf.mono hs).neg
      (neg_lt_neg hfx) (neg_lt_neg hfy)
    exact hne _ (hs hz) (neg_injective he)

abbrev AvoidedLevelByLastPoint := @exercise_5_8_5_conclusion

end Bruckner.ElementaryRealAnalysis.Chapter05
