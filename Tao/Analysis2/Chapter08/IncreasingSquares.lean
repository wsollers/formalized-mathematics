import Tao.Analysis2.Chapter08.SimpleSections

/-! PDF 200. Exhaust the plane by closed squares of positive
integer radius and apply monotone convergence a second time. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {E : Set Plane} {f : Plane → ℝ≥0∞}

theorem restrictToSet (he : Lebesgue E) (hf : NonnegativeMeasurable univ f) :
    NonnegativeMeasurable univ (E.indicator f) := by
  intro a
  by_cases h : (a:EReal) < 0
  · have eq : univ ∩ (fun p => ((E.indicator f p : ℝ≥0∞):EReal)) ⁻¹' Ioi (a:EReal) = univ :=
      eq_univ_of_forall fun p => ⟨mem_univ _,h.trans_le (EReal.coe_ennreal_nonneg _)⟩
    rw [eq]
    exact p171_l33.2
  have eq : univ ∩ (fun p => ((E.indicator f p : ℝ≥0∞):EReal)) ⁻¹' Ioi (a:EReal) =
      E ∩ (univ ∩ (fun p => (f p:EReal)) ⁻¹' Ioi (a:EReal)) := by
    ext p
    by_cases hp : p ∈ E <;> simp [hp,h]
  rw [eq]
  exact (lemma_7_4_4_c he (hf a)).1

theorem squareIncreases : Monotone squareSet := by
  intro n m h p hp
  have he : (n:ℝ) ≤ m := by exact_mod_cast h
  exact ⟨fun i => (neg_le_neg he).trans (hp.1 i),fun i => (hp.2 i).trans he⟩

theorem p200_l11 (f : Plane → ℝ≥0∞) :
    (∀ p, Monotone (fun k : ℕ => (squareSet (k+1)).indicator f p)) ∧
      (fun p => ⨆ k : ℕ, (squareSet (k+1)).indicator f p) = f := by
  constructor
  · intro p n m h
    dsimp only
    by_cases hp : p ∈ squareSet (n+1)
    · rw [indicator_of_mem hp,indicator_of_mem (squareIncreases (Nat.succ_le_succ h) hp)]
    rw [indicator_of_notMem hp]
    exact bot_le
  funext p
  obtain ⟨n,hn⟩ := exists_nat_gt (max |p 0| |p 1|)
  have hp : p ∈ squareSet (n+1) := by
    have h (i : Fin 2) : |p i| ≤ ((n+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      fin_cases i
      · exact ((le_max_left _ _).trans hn.le).trans (le_add_of_nonneg_right zero_le_one)
      · exact ((le_max_right _ _).trans hn.le).trans (le_add_of_nonneg_right zero_le_one)
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  apply le_antisymm
  · exact iSup_le fun k => by
      by_cases hx : p ∈ squareSet (k+1) <;> simp [hx]
  exact le_iSup_of_le n (indicator_of_mem hp f).ge

abbrev ExhaustionByIncreasingSquares := p200_l11

theorem p200_l08 (rev : Bool) (hf : NonnegativeMeasurable univ f) :
    Iterates rev f := by
  let u (k : ℕ) := (squareSet (k+1)).indicator f
  have hi (k) : Iterates rev (u k) :=
    p200_l18 rev (restrictToSet (squareMeasurable (k+1)) hf)
      (N := k+1) fun _ h => indicator_of_notMem h _
  have h := p200_l15 hi (p200_l11 f).1
  rwa [show (fun p => ⨆ k, u k p) = f from (p200_l11 f).2] at h

abbrev NonnegativeFubini := @p200_l08

end

end Tao.Analysis2.Chapter08
