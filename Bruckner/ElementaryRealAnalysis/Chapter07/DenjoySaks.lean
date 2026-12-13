import Bruckner.ElementaryRealAnalysis.Chapter07.DiniBoundsExceptional
import Bruckner.ElementaryRealAnalysis.Chapter07.DiniCore
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Monotone

/-! §7.13, Problem 7.13.11. The Denjoy–Young–Saks theorem.

Take running suprema of the tilted function on intervals with one fixed rational
endpoint. These envelopes, not the original function, are monotone. At a contact
point their derivatives give the reverse of the almost-everywhere inequality
from Exercise 7.8.10. No measurability of the contact sets is needed. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def DenjoyCases (f : ℝ → ℝ) (x : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∨
    (∃ d : ℝ, UpperRightDini f x = d ∧ LowerLeftDini f x = d ∧
      UpperLeftDini f x = ⊤ ∧ LowerRightDini f x = ⊥) ∨
    (∃ d : ℝ, UpperLeftDini f x = d ∧ LowerRightDini f x = d ∧
      UpperRightDini f x = ⊤ ∧ LowerLeftDini f x = ⊥) ∨
    (UpperLeftDini f x = ⊤ ∧ UpperRightDini f x = ⊤ ∧
      LowerLeftDini f x = ⊥ ∧ LowerRightDini f x = ⊥)

private def DenjoyPair (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℝ, UpperRightDini f x = d ∧ LowerLeftDini f x = d

private theorem denjoyPairOfMajorant {f g : ℝ → ℝ} {x : ℝ}
    (hgap : LowerLeftDini f x ≤ UpperRightDini f x)
    (hg : DifferentiableAt ℝ g x) (he : f x = g x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y) : DenjoyPair f x := by
  obtain ⟨hgr, _, _, hgl⟩ := (exercise_7_8_2_finite g x (deriv g x)).mp hg.hasDerivAt
  have hr : UpperRightDini f x ≤ UpperRightDini g x := by
    refine limsup_le_limsup ?_
    filter_upwards [hle.filter_mono (show 𝓝[>] x ≤ 𝓝 x from nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with y hy hxy
    rw [EReal.coe_le_coe_iff, slope_def_field, slope_def_field, he]
    exact div_le_div_of_nonneg_right ((sub_le_sub_iff_right _).2 hy)
      (sub_nonneg.mpr (mem_Ioi.mp hxy).le)
  have hl : LowerLeftDini g x ≤ LowerLeftDini f x := by
    refine liminf_le_liminf ?_
    filter_upwards [hle.filter_mono (show 𝓝[<] x ≤ 𝓝 x from nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with y hy hyx
    rw [EReal.coe_le_coe_iff, slope_def_field, slope_def_field, he]
    exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (mem_Iio.mp hyx).le)
      ((sub_le_sub_iff_right _).2 hy)
  rw [hgr] at hr
  rw [hgl] at hl
  exact ⟨deriv g x, le_antisymm hr (hl.trans hgap), le_antisymm (hgap.trans hr) hl⟩

/- The lower sentinel covers empty intervals; the upper cutoff covers unbounded
functions. Both are inactive at a contact strictly between the cutoffs. -/
private abbrev DenjoyHeights (g : ℝ → ℝ) (n : ℕ) (S : Set ℝ) : Set ℝ :=
  insert (-(n : ℝ)) ((fun t => min (n : ℝ) (g t)) '' S)

private theorem denjoyHeightsBounded (g : ℝ → ℝ) (n : ℕ) (S : Set ℝ) :
    BddAbove (DenjoyHeights g n S) := by
  refine ⟨(n : ℝ), ?_⟩
  rintro z (rfl | ⟨t, _, rfl⟩)
  · exact neg_le_self (Nat.cast_nonneg n)
  · exact min_le_left _ _

private theorem denjoyContacts (f : ℝ → ℝ) (I : ℚ → ℝ → Set ℝ)
    (hI : ∀ b, Monotone (I b) ∨ Antitone (I b)) :
    ∀ᵐ x ∂volume, ∀ m b : ℚ, (∀ᶠ y in 𝓝 x, y ∈ I b y) →
      (∀ y ∈ I b x, f y - (m : ℝ) * y ≤ f x - (m : ℝ) * x) → DenjoyPair f x := by
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun b => ?_
  let g (t : ℝ) := f t - (m : ℝ) * t
  let G (n : ℕ) (t : ℝ) := sSup (DenjoyHeights g n (I b t))
  have hd (n : ℕ) : ∀ᵐ x ∂volume, DifferentiableAt ℝ (G n) x := by
    have hs {u v : ℝ} (h : I b u ⊆ I b v) : G n u ≤ G n v :=
      csSup_le_csSup (denjoyHeightsBounded g n (I b v)) (insert_nonempty _ _)
        (insert_subset_insert (image_mono h))
    rcases hI b with hi | hi
    · have hG : Monotone (G n) := fun _ _ huv => hs (hi huv)
      exact hG.ae_differentiableAt
    · have hG : Monotone (-(G n)) := fun _ _ huv => neg_le_neg (hs (hi huv))
      filter_upwards [hG.ae_differentiableAt] with x hx
      simpa only [neg_neg] using hx.neg
  filter_upwards [ae_all_iff.mpr hd, (exercise_7_8_10 f).ae_notMem volume] with x hx hgap
  intro hmem hmax
  obtain ⟨n, hn⟩ := exists_nat_gt |g x|
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
  have hbound (y : ℝ) (hy : y ∈ I b y) : min (n : ℝ) (g y) ≤ G n y :=
    le_csSup (denjoyHeightsBounded g n (I b y)) (Or.inr ⟨y, hy, rfl⟩)
  have he : G n x = g x := by
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) ?_
    · rintro z (rfl | ⟨t, ht, rfl⟩)
      · exact hlo.le
      · exact (min_le_right _ _).trans (hmax t ht)
    · simpa only [min_eq_right hhi.le] using hbound x hmem.self_of_nhds
  have hlt : ∀ᶠ y in 𝓝 x, G n y < (n : ℝ) :=
    (hx n).continuousAt.eventually_mem (Iio_mem_nhds (he.le.trans_lt hhi))
  have hlinear : DifferentiableAt ℝ (fun t : ℝ => (m : ℝ) * t) x :=
    differentiableAt_id.const_mul _
  refine denjoyPairOfMajorant (not_lt.mp hgap) ((hx n).add hlinear) ?_ ?_
  · change f x = G n x + (m : ℝ) * x
    rw [he]
    exact (sub_add_cancel _ _).symm
  · filter_upwards [hmem, hlt] with y hy hny
    change f y ≤ G n y + (m : ℝ) * y
    apply sub_le_iff_le_add.mp
    exact (min_le_iff.mp (hbound y hy)).resolve_left hny.not_ge

private theorem denjoyDichotomy (f : ℝ → ℝ) :
    ∀ᵐ x ∂volume, DenjoyPair f x ∨ (UpperRightDini f x = ⊤ ∧ LowerLeftDini f x = ⊥) := by
  have hR := denjoyContacts f (fun b t => Ico t (b : ℝ))
    (fun _ => Or.inr fun _ _ h _ ht => ⟨h.trans ht.1, ht.2⟩)
  have hL := denjoyContacts f (fun a t => Ioc (a : ℝ) t)
    (fun _ => Or.inl fun _ _ h _ ht => ⟨ht.1, ht.2.trans h⟩)
  filter_upwards [hR, hL] with x hr hl
  by_cases htop : UpperRightDini f x = ⊤
  · by_cases hbot : LowerLeftDini f x = ⊥
    · exact Or.inr ⟨htop, hbot⟩
    obtain ⟨m, _, hm⟩ := EReal.exists_rat_btwn_of_lt (bot_lt_iff_ne_bot.mpr hbot)
    obtain ⟨c, hc, hs⟩ := (nhdsLT_basis x).eventually_iff.mp (eventually_lt_of_lt_liminf hm)
    obtain ⟨a, hca, hax⟩ := exists_rat_btwn hc
    refine Or.inl (hl m a ?_ ?_)
    · filter_upwards [Ioi_mem_nhds hax] with y hy using ⟨hy, le_rfl⟩
    · intro y hy
      rcases eq_or_lt_of_le hy.2 with he | hyx
      · subst y
        exact le_rfl
      have h : ((m : ℝ) : EReal) < (slope f x y : EReal) := hs ⟨hca.trans hy.1, hyx⟩
      rw [EReal.coe_lt_coe_iff, slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hyx)] at h
      nlinarith only [h]
  · obtain ⟨m, hm, _⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr htop)
    obtain ⟨c, hc, hs⟩ := (nhdsGT_basis x).eventually_iff.mp (eventually_lt_of_limsup_lt hm)
    obtain ⟨b, hxb, hbc⟩ := exists_rat_btwn hc
    refine Or.inl (hr m b ?_ ?_)
    · filter_upwards [Iio_mem_nhds hxb] with y hy using ⟨le_rfl, hy⟩
    · intro y hy
      rcases eq_or_lt_of_le hy.1 with he | hxy
      · subst y
        exact le_rfl
      have h : (slope f x y : EReal) < ((m : ℝ) : EReal) := hs ⟨hxy, hy.2.trans hbc⟩
      rw [EReal.coe_lt_coe_iff, slope_def_field, div_lt_iff₀ (sub_pos.mpr hxy)] at h
      nlinarith only [h]

private theorem denjoyOtherDichotomy (f : ℝ → ℝ) :
    ∀ᵐ x ∂volume, (∃ d : ℝ, UpperLeftDini f x = d ∧ LowerRightDini f x = d) ∨
      (UpperLeftDini f x = ⊤ ∧ LowerRightDini f x = ⊥) := by
  filter_upwards [denjoyDichotomy (-f)] with x hx
  have he : (fun y => (slope (-f) x y : EReal)) = -(fun y => (slope f x y : EReal)) := by
    funext y
    change (slope (fun t => -f t) x y : EReal) = -(slope f x y : EReal)
    rw [slope_neg, EReal.coe_neg]
  have hr : UpperRightDini (-f) x = -LowerRightDini f x := by
    rw [UpperRightDini, he, EReal.limsup_neg] <;> rfl
  have hl : LowerLeftDini (-f) x = -UpperLeftDini f x := by
    rw [LowerLeftDini, he, EReal.liminf_neg] <;> rfl
  rcases hx with ⟨d, hd, hd'⟩ | ⟨ht, hb⟩
  · rw [hr] at hd
    rw [hl] at hd'
    exact Or.inl ⟨-d, by rw [EReal.coe_neg, ← hd', neg_neg], by rw [EReal.coe_neg, ← hd, neg_neg]⟩
  · rw [hr, EReal.neg_eq_top_iff] at ht
    rw [hl, EReal.neg_eq_bot_iff] at hb
    exact Or.inr ⟨hb, ht⟩

/-- PDF 495:28–33. This whole-line form implies the result on every closed interval. -/
theorem p495_l28 (f : ℝ → ℝ) : ∀ᵐ x ∂volume, DenjoyCases f x := by
  filter_upwards [denjoyDichotomy f, denjoyOtherDichotomy f] with x hp hq
  rcases hp with ⟨d, hr, hl⟩ | ⟨hr, hl⟩ <;> rcases hq with ⟨e, hu, hv⟩ | ⟨hu, hv⟩
  · have h₁ : LowerLeftDini f x ≤ UpperLeftDini f x := liminf_le_limsup
    have h₂ : LowerRightDini f x ≤ UpperRightDini f x := liminf_le_limsup
    rw [hl, hu] at h₁
    rw [hv, hr] at h₂
    have he := le_antisymm h₂ h₁
    exact Or.inl ((exercise_7_8_2_finite f x d).mpr
      ⟨hr, hv.trans he, hu.trans he, hl⟩).differentiableAt
  · exact Or.inr (Or.inl ⟨d, hr, hl, hu, hv⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, hu, hv, hr, hl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hu, hr, hl, hv⟩))

abbrev DenjoyYoungSaksTheorem := p495_l28

end

end Bruckner.ElementaryRealAnalysis.Chapter07
