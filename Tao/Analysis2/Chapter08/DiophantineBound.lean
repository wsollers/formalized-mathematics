import Tao.Analysis2.Chapter08.RationalApproximations

/-! Exercise 8.2.7. Use the rational exponent 3. Shrink a
rational constant to handle the finitely many exceptional
approximations of an irrational point. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

def diophantine (x : ℝ) :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
    C / |(q:ℝ)|^p < |x - (a:ℝ) / q|

def cubicBound (x : ℝ) :=
  ∃ C : ℚ, 0 < C ∧ ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
    (C:ℝ) / |(q:ℝ)|^(3:ℝ) < |x - (a:ℝ) / q|

theorem cubicImpliesDiophantine {x : ℝ} (h : cubicBound x) : diophantine x := by
  obtain ⟨C,hc,he⟩ := h
  exact ⟨3,C,by norm_num,by exact_mod_cast hc,he⟩

theorem commonRationalBound {T : Set (ℤ × ℕ)} (ht : T.Finite) {x : ℝ}
    (hx : x ∉ rationalPoints) :
    ∃ C : ℚ, 0 < C ∧ C ≤ 1 ∧ ∀ u ∈ T,
      approximationRadius 3 C u.2 < |x - u.1 / ((u.2:ℝ)+1)| := by
  induction T,ht using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert u T _ _ ih =>
    obtain ⟨C,hC,hC₁,h⟩ := ih
    let d := ((u.2:ℝ)+1)^(3:ℝ)
    have hd : 0 < d := by unfold d; positivity
    have hn : x ≠ (u.1:ℝ) / ((u.2:ℝ)+1) := by
      intro he
      exact hx ⟨(u.1:ℚ) / ((u.2:ℚ)+1),by push_cast; exact he.symm⟩
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) hd)
    have hr₀ : (0:ℚ) < r := by exact_mod_cast hr
    refine ⟨min C r,lt_min hC hr₀,(min_le_left _ _).trans hC₁,?_⟩
    intro v hv
    rcases mem_insert_iff.mp hv with rfl|hv
    · exact (div_lt_iff₀ hd).mpr ((show ((min C r:ℚ):ℝ) ≤ r by
        exact_mod_cast min_le_right C r).trans_lt hr')
    · exact (div_le_div_of_nonneg_right (show ((min C r:ℚ):ℝ) ≤ C by
        exact_mod_cast min_le_left C r) (by positivity : 0 ≤ ((v.2:ℝ)+1)^(3:ℝ))).trans_lt
        (h v hv)

theorem p191_l46 {x : ℝ} (hx : x ∉ rationalPoints)
    (ht : (goodPairs 3 1 x).Finite) : cubicBound x := by
  obtain ⟨C,hC,hC₁,h⟩ := commonRationalBound ht hx
  have all (a : ℤ) (k : ℕ) :
      approximationRadius 3 C k < |x - a / ((k:ℝ)+1)| := by
    by_cases hm : (a,k) ∈ goodPairs 3 1 x
    · exact h (a,k) hm
    change ¬ |x - a / ((k:ℝ)+1)| ≤ approximationRadius 3 1 k at hm
    exact (div_le_div_of_nonneg_right (show (C:ℝ) ≤ 1 by exact_mod_cast hC₁)
      (by positivity : 0 ≤ ((k:ℝ)+1)^(3:ℝ))).trans_lt (lt_of_not_ge hm)
  refine ⟨C,hC,?_⟩
  rintro (q|q) hq a
  · cases q with
    | zero => exact (hq rfl).elim
    | succ k =>
      have he : ((Int.ofNat (k+1):ℤ):ℝ) = (k:ℝ)+1 := by simp
      rw [he,abs_of_pos (by positivity : (0:ℝ) < k+1)]
      exact all a k
  · have he : ((Int.negSucc q:ℤ):ℝ) = -((q:ℝ)+1) := by simp
    rw [he,abs_neg,abs_of_pos (by positivity : (0:ℝ) < q+1)]
    simpa only [approximationRadius,Int.cast_neg,div_neg,neg_div] using all (-a) q

abbrev RationalDiophantineParameters := @p191_l46

end

end Tao.Analysis2.Chapter08
