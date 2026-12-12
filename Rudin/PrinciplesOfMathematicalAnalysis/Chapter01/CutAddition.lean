import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.DedekindCuts
import Mathlib.Data.Int.LeastGreatest

/-! Chapter 1 appendix, Step 4: addition and additive inverses of rational cuts. -/
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def appendix_cut_sum_set (a b : appendix_cut) : Set ℚ :=
  {p | ∃ r ∈ a.val, ∃ s ∈ b.val, p = r + s}
abbrev DedekindCutSumSet := @appendix_cut_sum_set

theorem appendix_cut_sum_is_cut (a b : appendix_cut) :
    appendix_cut_predicate (appendix_cut_sum_set a b) := by
  obtain ⟨r, hr⟩ := a.property.1
  obtain ⟨s, hs⟩ := b.property.1
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem a.val).mp a.property.2.1
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem b.val).mp b.property.2.1
  refine ⟨⟨r + s, r, hr, s, hs, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have hmem : u + v ∈ appendix_cut_sum_set a b := h.symm ▸ Set.mem_univ _
    obtain ⟨r, hr, s, hs, heq⟩ := hmem
    have := appendix_cut_member_lt_nonmember a hr hu
    have := appendix_cut_member_lt_nonmember b hs hv
    linarith
  · rintro p ⟨r, hr, s, hs, rfl⟩ q hq
    exact ⟨q - s, appendix_cut_lower a hr (by linarith), s, hs, by ring⟩
  · rintro p ⟨r, hr, s, hs, rfl⟩
    obtain ⟨t, ht, hrt⟩ := appendix_cut_no_largest a hr
    exact ⟨t + s, ⟨t, ht, s, hs, rfl⟩, by linarith⟩
abbrev SumOfDedekindCutsIsCut := @appendix_cut_sum_is_cut

def appendix_cut_add (a b : appendix_cut) : appendix_cut :=
  ⟨appendix_cut_sum_set a b, appendix_cut_sum_is_cut a b⟩
abbrev DedekindCutAddition := @appendix_cut_add

def appendix_cut_zero : appendix_cut := ⟨Set.Iio 0, helper_rational_lower_ray_cut 0⟩
abbrev DedekindZeroCut := @appendix_cut_zero

theorem appendix_cut_add_comm (a b : appendix_cut) :
    appendix_cut_add a b = appendix_cut_add b a := by
  apply Subtype.ext
  apply Set.ext
  intro p
  constructor <;> rintro ⟨r, hr, s, hs, heq⟩
  · exact ⟨s, hs, r, hr, heq.trans (add_comm _ _)⟩
  · exact ⟨s, hs, r, hr, heq.trans (add_comm _ _)⟩
abbrev DedekindAdditionCommutative := @appendix_cut_add_comm

theorem appendix_cut_add_assoc (a b c : appendix_cut) :
    appendix_cut_add (appendix_cut_add a b) c = appendix_cut_add a (appendix_cut_add b c) := by
  apply Subtype.ext
  apply Set.ext
  intro p
  constructor
  · rintro ⟨r, ⟨u, hu, v, hv, rfl⟩, s, hs, rfl⟩
    exact ⟨u, hu, v + s, ⟨v, hv, s, hs, rfl⟩, add_assoc _ _ _⟩
  · rintro ⟨r, hr, s, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨r + u, ⟨r, hr, u, hu, rfl⟩, v, hv, (add_assoc _ _ _).symm⟩
abbrev DedekindAdditionAssociative := @appendix_cut_add_assoc

theorem appendix_cut_add_zero (a : appendix_cut) : appendix_cut_add a appendix_cut_zero = a := by
  apply Subtype.ext
  apply Set.ext
  intro p
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    exact appendix_cut_lower a hr (by change s < 0 at hs; linarith)
  · intro hp
    obtain ⟨r, hr, hpr⟩ := appendix_cut_no_largest a hp
    exact ⟨r, hr, p - r, (show p - r < 0 by linarith), by ring⟩
abbrev DedekindAdditionZero := @appendix_cut_add_zero

def appendix_cut_neg_set (a : appendix_cut) : Set ℚ :=
  {p | ∃ r : ℚ, 0 < r ∧ -p - r ∉ a.val}
abbrev DedekindNegativeCutSet := @appendix_cut_neg_set

theorem appendix_cut_neg_membership (a : appendix_cut) (p : ℚ) :
    p ∈ appendix_cut_neg_set a ↔ ∃ q : ℚ, q < -p ∧ q ∉ a.val := by
  constructor
  · rintro ⟨r, hr, hnr⟩
    exact ⟨-p - r, by linarith, hnr⟩
  · rintro ⟨q, hq, hnq⟩
    exact ⟨-p - q, by linarith, by simpa using hnq⟩
abbrev DedekindNegativeCutMembership := @appendix_cut_neg_membership

theorem appendix_cut_neg_is_cut (a : appendix_cut) :
    appendix_cut_predicate (appendix_cut_neg_set a) := by
  obtain ⟨s, hs⟩ := (Set.ne_univ_iff_exists_notMem a.val).mp a.property.2.1
  obtain ⟨q, hq⟩ := a.property.1
  refine ⟨⟨-s - 1, 1, by norm_num, by simpa using hs⟩, ?_, ?_, ?_⟩
  · intro h
    have hm : -q ∈ appendix_cut_neg_set a := h.symm ▸ Set.mem_univ _
    obtain ⟨r, hr, hn⟩ := hm
    exact hn (appendix_cut_lower a hq (by linarith))
  · rintro p ⟨r, hr, hn⟩ q hqp
    exact ⟨r, hr, appendix_cut_complement_upper a hn (by linarith)⟩
  · rintro p ⟨r, hr, hn⟩
    refine ⟨p + r / 2, ⟨r / 2, by linarith, ?_⟩, by linarith⟩
    have heq : -(p + r / 2) - r / 2 = -p - r := by ring
    rw [heq]
    exact hn
abbrev NegativeOfDedekindCutIsCut := @appendix_cut_neg_is_cut

def appendix_cut_neg (a : appendix_cut) : appendix_cut :=
  ⟨appendix_cut_neg_set a, appendix_cut_neg_is_cut a⟩
abbrev DedekindCutNegation := @appendix_cut_neg

theorem appendix_cut_add_neg_subset (a : appendix_cut) :
    appendix_cut_add a (appendix_cut_neg a) ≤ appendix_cut_zero := by
  rintro p ⟨r, hr, s, ⟨t, ht, hn⟩, rfl⟩
  have h := appendix_cut_member_lt_nonmember a hr hn
  change r + s < 0
  linarith
abbrev DedekindCutPlusNegativeSubsetZero := @appendix_cut_add_neg_subset

theorem appendix_cut_archimedean_boundary (a : appendix_cut) {w : ℚ} (hw : 0 < w) :
    ∃ n : ℤ, (n : ℚ) * w ∈ a.val ∧ ((n : ℚ) + 1) * w ∉ a.val := by
  obtain ⟨p, hp⟩ := a.property.1
  obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem a.val).mp a.property.2.1
  obtain ⟨l, hl⟩ := exists_int_lt (p / w)
  obtain ⟨u, hu⟩ := exists_int_gt (q / w)
  have hlp : (l : ℚ) * w < p := (lt_div_iff₀ hw).mp hl
  have hqu : q < (u : ℚ) * w := (div_lt_iff₀ hw).mp hu
  have hb : ∃ u : ℤ, ∀ n : ℤ, (n : ℚ) * w ∈ a.val → n ≤ u := by
    refine ⟨u, ?_⟩
    intro n hn
    have hnq := appendix_cut_member_lt_nonmember a hn hq
    have hnu : (n : ℚ) < u := (mul_lt_mul_iff_left₀ hw).mp (hnq.trans hqu)
    exact le_of_lt (by exact_mod_cast hnu)
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd hb
    ⟨l, appendix_cut_lower a hp hlp⟩
  refine ⟨n, hn, ?_⟩
  intro hnext
  have hm := hmax (n + 1) (by simpa using hnext)
  omega
abbrev DedekindCutArchimedeanBoundary := @appendix_cut_archimedean_boundary

theorem appendix_cut_zero_subset_add_neg (a : appendix_cut) :
    appendix_cut_zero ≤ appendix_cut_add a (appendix_cut_neg a) := by
  intro v hv
  change v < 0 at hv
  let w : ℚ := -v / 2
  have hw : 0 < w := by dsimp [w]; linarith
  obtain ⟨n, hn, hnext⟩ := appendix_cut_archimedean_boundary a hw
  refine ⟨(n : ℚ) * w, hn, -((n : ℚ) + 2) * w, ?_, ?_⟩
  · refine ⟨w, hw, ?_⟩
    have heq : -(-((n : ℚ) + 2) * w) - w = ((n : ℚ) + 1) * w := by ring
    rw [heq]
    exact hnext
  · dsimp [w]; ring
abbrev ZeroCutSubsetDedekindCutPlusNegative := @appendix_cut_zero_subset_add_neg

theorem appendix_cut_add_neg (a : appendix_cut) :
    appendix_cut_add a (appendix_cut_neg a) = appendix_cut_zero :=
  le_antisymm (appendix_cut_add_neg_subset a) (appendix_cut_zero_subset_add_neg a)
abbrev DedekindAdditionInverse := @appendix_cut_add_neg

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
