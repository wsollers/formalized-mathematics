import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.CutAddition

/-! Chapter 1 appendix, Step 5; PDF 28, printed page 19. -/
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

theorem helper_cut_zero_add (a : appendix_cut) : appendix_cut_add appendix_cut_zero a = a := by
  rw [appendix_cut_add_comm, appendix_cut_add_zero]
abbrev DedekindZeroAddition := @helper_cut_zero_add

theorem helper_cut_neg_add (a : appendix_cut) :
    appendix_cut_add (appendix_cut_neg a) a = appendix_cut_zero := by
  rw [appendix_cut_add_comm, appendix_cut_add_neg]
abbrev DedekindNegativeAddition := @helper_cut_neg_add

theorem appendix_cut_add_cancel {a b c : appendix_cut}
    (h : appendix_cut_add a b = appendix_cut_add a c) : b = c := by
  have h' := congrArg (appendix_cut_add (appendix_cut_neg a)) h
  simpa only [← appendix_cut_add_assoc, helper_cut_neg_add, helper_cut_zero_add] using h'
abbrev DedekindAdditiveCancellation := @appendix_cut_add_cancel

theorem appendix_cut_zero_unique {a b : appendix_cut}
    (h : appendix_cut_add a b = a) : b = appendix_cut_zero := by
  apply appendix_cut_add_cancel (a := a)
  rw [h, appendix_cut_add_zero]
abbrev DedekindAdditiveIdentityUnique := @appendix_cut_zero_unique

theorem appendix_cut_neg_unique {a b : appendix_cut}
    (h : appendix_cut_add a b = appendix_cut_zero) : b = appendix_cut_neg a := by
  apply appendix_cut_add_cancel (a := a)
  rw [h, appendix_cut_add_neg]
abbrev DedekindAdditiveInverseUnique := @appendix_cut_neg_unique

theorem appendix_cut_neg_neg (a : appendix_cut) : appendix_cut_neg (appendix_cut_neg a) = a := by
  exact (appendix_cut_neg_unique (helper_cut_neg_add a)).symm
abbrev DedekindNegationInvolutive := @appendix_cut_neg_neg

theorem appendix_cut_add_mono (a : appendix_cut) {b c : appendix_cut} (h : b ≤ c) :
    appendix_cut_add a b ≤ appendix_cut_add a c := by
  rintro p ⟨r, hr, s, hs, heq⟩
  exact ⟨r, hr, s, h hs, heq⟩
abbrev DedekindAdditionPreservesInclusion := @appendix_cut_add_mono

theorem appendix_cut_add_strict_mono (a : appendix_cut) {b c : appendix_cut} (h : b < c) :
    appendix_cut_add a b < appendix_cut_add a c := by
  apply lt_of_le_of_ne (appendix_cut_add_mono a h.le)
  intro heq
  exact (ne_of_lt h) (appendix_cut_add_cancel heq)
abbrev DedekindAdditionPreservesStrictOrder := @appendix_cut_add_strict_mono

theorem appendix_cut_positive_iff_neg_negative (a : appendix_cut) :
    appendix_cut_zero < a ↔ appendix_cut_neg a < appendix_cut_zero := by
  constructor
  · intro h
    have hh := appendix_cut_add_strict_mono (appendix_cut_neg a) h
    simpa only [appendix_cut_add_zero, helper_cut_neg_add] using hh
  · intro h
    have hh := appendix_cut_add_strict_mono a h
    simpa only [appendix_cut_add_neg, appendix_cut_add_zero] using hh
abbrev DedekindPositiveIffNegativeOpposite := @appendix_cut_positive_iff_neg_negative

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

