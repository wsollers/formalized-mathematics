import Hunter.AnIntroductionToRealAnalysis.Chapter03.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02
open scoped Real

variable {a b d : ℝ} {f : ℝ → ℝ}

theorem p036_l70 {I : Set ℝ} (hi : I.OrdConnected) (hf : ContinuousOn f I)
    (ha : a ∈ I) (hb : b ∈ I) :
    Icc (f a) (f b) ⊆ f '' I ∧ Icc (f b) (f a) ⊆ f '' I :=
  ⟨hi.isPreconnected.intermediate_value ha hb hf, hi.isPreconnected.intermediate_value hb ha hf⟩

abbrev BetweenAnyTwoValues := @p036_l70

theorem p037_l08 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    let E := {x ∈ Icc a b | f x < 0}
    E.Nonempty ∧ b ∈ upperBounds E ∧ sSup E ∈ Ioo a b ∧ f (sSup E) = 0 := by
  intro E
  have hmem : a ∈ E := ⟨⟨le_rfl, hab⟩, ha⟩
  have hne : E.Nonempty := ⟨a, hmem⟩
  have hbd : b ∈ upperBounds E := fun _ hx => hx.1.2
  have hB : BddAbove E := ⟨b, hbd⟩
  let c := sSup E
  have hc : c ∈ Icc a b := ⟨le_csSup hB hmem, csSup_le hne (fun _ hx => hbd hx)⟩
  have hz : f c = 0 := by
    by_contra h
    obtain ⟨δ, hd, hs⟩ := (definition_3_1 hc f).mp (hf _ hc) (|f c| / 2) (by positivity)
    rcases lt_or_gt_of_ne h with hl | hr
    · have hcb : c < b := hc.2.lt_of_ne (fun he => hl.not_ge (he.symm ▸ hb.le))
      obtain ⟨x, hx, hu⟩ := exists_between (lt_min hcb (lt_add_of_pos_right c hd))
      obtain ⟨hx', hx''⟩ := lt_min_iff.mp hu
      have hm : x ∈ Icc a b := ⟨hc.1.trans hx.le, hx'.le⟩
      have hi := (abs_lt.mp (hs x hm (abs_lt.mpr ⟨by linarith, by linarith⟩))).2
      rw [abs_of_neg hl] at hi
      exact hx.not_ge (le_csSup hB (show x ∈ E from ⟨hm, by linarith⟩))
    · obtain ⟨x, hx, hxl⟩ := exists_lt_of_lt_csSup hne (sub_lt_self c hd)
      have hxu : x ≤ c := le_csSup hB hx
      have hi := (abs_lt.mp (hs x hx.1 (abs_lt.mpr ⟨by linarith, by linarith⟩))).1
      rw [abs_of_pos hr] at hi
      linarith [hx.2]
  exact ⟨hne, hbd, ⟨hc.1.lt_of_ne (fun he => ha.ne ((congrArg f he).trans hz)),
    hc.2.lt_of_ne (fun he => hb.ne (hz.symm.trans (congrArg f he)))⟩, hz⟩

abbrev SupremumOfNegativeRegion := @p037_l08

theorem theorem_3_40 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) :
    ∃ c ∈ Ioo a b, f c = 0 := by
  rcases h with h | h
  · exact ⟨_, (p037_l08 hab hf h.1 h.2).2.2⟩
  · obtain ⟨_, _, hc, he⟩ := p037_l08 hab hf.neg (neg_neg_of_pos h.1) (neg_pos.mpr h.2)
    exact ⟨_, hc, neg_eq_zero.mp he⟩

abbrev SignChangeGivesInteriorZero := @theorem_3_40

def separated : Set ℝ := Icc (-2) (-1) ∪ Icc 1 2

lemma sign_off_zero {x : ℝ} (hx : x ≠ 0) : ContinuousAt Real.sign x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [ContinuousAt, Real.sign_of_neg hn]
    exact tendsto_const_nhds.congr' ((gt_mem_nhds hn).mono fun _ h => (Real.sign_of_neg h).symm)
  · rw [ContinuousAt, Real.sign_of_pos hp]
    exact tendsto_const_nhds.congr' ((lt_mem_nhds hp).mono fun _ h => (Real.sign_of_pos h).symm)

lemma separated_sign {x : ℝ} (hx : x ∈ separated) :
    (x < 0 ∧ Real.sign x = -1) ∨ (0 < x ∧ Real.sign x = 1) := by
  rcases hx with hx | hx
  · have hn : x < 0 := by linarith [hx.2]
    exact .inl ⟨hn, Real.sign_of_neg hn⟩
  · have hp : 0 < x := by linarith [hx.1]
    exact .inr ⟨hp, Real.sign_of_pos hp⟩

theorem example_3_41 :
    IsCompact separated ∧ ¬ IsPreconnected separated ∧ ContinuousOn Real.sign separated ∧
    Real.sign (-2) < 0 ∧ 0 < Real.sign 2 ∧ ∀ x ∈ separated, Real.sign x ≠ 0 := by
  refine ⟨isCompact_Icc.union isCompact_Icc, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hx := h.Icc_subset (show (-2 : ℝ) ∈ separated by norm_num [separated])
      (show (2 : ℝ) ∈ separated by norm_num [separated]) (show (0 : ℝ) ∈ Icc (-2) 2 by norm_num)
    norm_num [separated] at hx
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    apply sign_off_zero
    exact (separated_sign hx).elim (fun h => h.1.ne) (fun h => h.1.ne')
  · rw [Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)]; norm_num
  · rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  · intro x hx
    rcases separated_sign hx with h | h <;> rw [h.2] <;> norm_num

abbrev SeparatedSignWithoutZero := example_3_41

def step (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem example_3_42 :
    step (-1) < 0 ∧ 0 < step 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, step x ≠ 0) ∧
    ¬ ContinuousWithinAt step (Icc (-1) 1) 0 := by
  refine ⟨by norm_num [step], by norm_num [step], fun x _ => ?_, fun h => ?_⟩
  · unfold step; split <;> norm_num
  · have hl : Tendsto step (𝓝[<] 0) (𝓝 (-1)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
        (if_pos (show x < 0 from hx) : step x = -1).symm)
    have hc := h.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have he := tendsto_nhds_unique hl (hc.continuousWithinAt (s := Iio 0)).tendsto
    norm_num [step] at he

abbrev DiscontinuousSignChange := example_3_42

def quadratic (x : ℝ) := x ^ 2 - 2

theorem example_3_43 :
    ContinuousOn quadratic (Icc 1 2) ∧ quadratic 1 < 0 ∧ 0 < quadratic 2 ∧
    StrictMonoOn quadratic (Ici 0) ∧ (∃ x ∈ Ioo (1 : ℝ) 2, x ^ 2 = 2) ∧
    ∃! x : ℝ, 0 < x ∧ x ^ 2 = 2 := by
  have hf : ContinuousOn quadratic (Icc 1 2) :=
    ((continuous_id.pow 2).sub continuous_const).continuousOn
  have ha : quadratic 1 < 0 := by norm_num [quadratic]
  have hb : 0 < quadratic 2 := by norm_num [quadratic]
  have hm : StrictMonoOn quadratic (Ici 0) := by
    intro x hx y hy h
    unfold quadratic
    linarith [(sq_lt_sq₀ (show 0 ≤ x from hx) (show 0 ≤ y from hy)).mpr h]
  obtain ⟨x, hx, he⟩ := theorem_3_40 (by norm_num) hf (.inl ⟨ha, hb⟩)
  have hs := sub_eq_zero.mp he
  have hp := zero_lt_one.trans hx.1
  refine ⟨hf, ha, hb, hm, ⟨x, hx, hs⟩, x, ⟨hp, hs⟩, fun y hy => ?_⟩
  exact hm.injOn hy.1.le hp.le (by simp [quadratic, hy.2, hs])

abbrev PositiveSquareRootByCrossing := example_3_43

theorem p038_l20 : quadratic (3 / 2) = 1 / 4 ∧ quadratic (5 / 4) < 0 ∧
    1 < √2 ∧ √2 < 3 / 2 ∧ 5 / 4 < √2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  refine ⟨by norm_num [quadratic], by norm_num [quadratic], ?_, ?_, ?_⟩ <;> nlinarith

abbrev FirstRootBrackets := p038_l20

def bisect (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if f m ≤ 0 then (m, p.2) else (p.1, m)

theorem p038_l28 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) (n : ℕ) :
    let p := (bisect f)^[n] (a, b)
    Icc p.1 p.2 ⊆ Icc a b ∧ p.2 - p.1 = (b - a) / 2 ^ n ∧
    f p.1 ≤ 0 ∧ 0 ≤ f p.2 ∧ ∃ x ∈ Icc p.1 p.2, f x = 0 := by
  have hi (k : ℕ) :
      let p := (bisect f)^[k] (a, b)
      a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 = (b - a) / 2 ^ k ∧
        f p.1 ≤ 0 ∧ 0 ≤ f p.2 := by
    induction k with
    | zero => simpa using And.intro hab (And.intro ha hb)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hl, hm, hu, hw, h1, h2⟩ := ih
      rw [pow_succ, div_mul_eq_div_div, ← hw]
      dsimp only [bisect]
      split <;> (try dsimp only) <;> refine ⟨by linarith, by linarith, by linarith, by ring,
        by first | assumption | linarith, by first | assumption | linarith⟩
  obtain ⟨hl, hm, hu, hw, h1, h2⟩ := hi n
  have hs := Icc_subset_Icc hl hu
  exact ⟨hs, hw, h1, h2, intermediate_value_Icc hm (hf.mono hs) ⟨h1, h2⟩⟩

abbrev BisectionBracketInvariant := @p038_l28

theorem p038_l29 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    Tendsto (fun n : ℕ => let p := (bisect f)^[n] (a, b); p.2 - p.1) atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := b - a)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).congr'
      (Eventually.of_forall fun n => (p038_l28 hab hf ha hb n).2.1.symm)

abbrev ShrinkingBisectionWidths := @p038_l29

theorem p038_l31 :
    let g := fun x : ℚ => x ^ 2 - 2
    ContinuousOn g (Icc 1 2) ∧ g 1 < 0 ∧ 0 < g 2 ∧ ∀ x ∈ Icc (1 : ℚ) 2, g x ≠ 0 := by
  intro g
  refine ⟨((continuous_id.pow 2).sub continuous_const).continuousOn,
    by norm_num [g], by norm_num [g], fun x hx h => ?_⟩
  have he : (x : ℝ) ^ 2 = 2 := by exact_mod_cast (sub_eq_zero.mp h : x ^ 2 = 2)
  have hp : 0 ≤ (x : ℝ) := by exact_mod_cast (zero_le_one.trans hx.1)
  exact irrational_sqrt_two ⟨x, by rw [← he, Real.sqrt_sq hp]⟩

abbrev RationalCrossingHasNoRoot := p038_l31

theorem theorem_3_44 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : f a < d ∧ d < f b ∨ f b < d ∧ d < f a) : ∃ c ∈ Ioo a b, f c = d := by
  have hg : ContinuousOn (fun x => f x - d) (Icc a b) := hf.sub continuousOn_const
  have hs : f a - d < 0 ∧ 0 < f b - d ∨ 0 < f a - d ∧ f b - d < 0 := by
    rcases h with ⟨l, r⟩ | ⟨l, r⟩
    · exact .inl ⟨sub_neg.mpr l, sub_pos.mpr r⟩
    · exact .inr ⟨sub_pos.mpr r, sub_neg.mpr l⟩
  obtain ⟨x, hx, he⟩ := theorem_3_40 hab hg hs
  exact ⟨x, hx, sub_eq_zero.mp he⟩

abbrev StrictIntermediateValue := @theorem_3_44

theorem theorem_3_45 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, IsMinOn f (Icc a b) x ∧ IsMaxOn f (Icc a b) y ∧
      f '' Icc a b = Icc (f x) (f y) := by
  obtain ⟨_, _, ⟨y, hy, hu⟩, x, hx, hl⟩ := p034_l13 hab hf
  refine ⟨x, hx, y, hy, hl, hu, Subset.antisymm ?_ (isPreconnected_Icc.intermediate_value hx hy hf)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨isMinOn_iff.mp hl z hz, isMaxOn_iff.mp hu z hz⟩

abbrev AttainedIntervalImage := @theorem_3_45

end Hunter.AnIntroductionToRealAnalysis.Chapter03
