import Trench.IntroductionToRealAnalysis.Chapter04.RayApplications

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open Chapter02 (p106_l63)
open Chapter03 (logProduct)
open scoped Topology

def denominator (q : ℕ → ℝ) (m : ℕ) (n : ℕ) :=
  ∏ j ∈ Finset.range m, p106_l63 j n ^ (q j+1)
def logTerms (q : ℕ → ℝ) (m : ℕ) (n : ℕ) := 1/denominator q (m+1) n
def decides (q : ℕ → ℝ) (m : ℕ) :=
  ∃ k ≤ m, 0 < q k ∧ ∀ j < k, q j = 0

lemma oneLogLevel (m : ℕ) (q : ℕ → ℝ) (h : ∀ j < m, q j = 0) :
    seriesConv (logTerms q m) ↔ 0 < q m := by
  have t (n : ℕ) : denominator q m n = logProduct m n := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [h j (Finset.mem_range.mp hj),zero_add,rpow_one]
  have e : logTerms q m = fun n : ℕ => 1/(logProduct m n*p106_l63 m n^(q m+1)) := by
    ext n
    rw [logTerms,denominator,Finset.prod_range_succ,← denominator,t]
  rw [e]
  cases m with
  | zero =>
    simpa [logProduct,p106_l63] using (integralPowerCriterion (q 0+1)).trans
      (show 1 < q 0+1 ↔ 0 < q 0 by constructor <;> intro t <;> linarith)
  | succ k =>
    exact (exercise_4_3_11 k (q (k+1)+1)).trans (by constructor <;> intro t <;> linarith)

def bump (q : ℕ → ℝ) (m : ℕ) (d : ℝ) (j : ℕ) := if j = m then q j+d else q j

lemma earlierDecision (q : ℕ → ℝ) (m : ℕ) (h : ¬∀ j < m+1, q j = 0)
    (d : ℝ) (w : q m ≠ 0 → (0 < q m+d ↔ 0 < q m)) :
    decides (bump q m d) m ↔ decides q (m+1) := by
  have u (j) (e : j < m) : bump q m d j = q j := if_neg e.ne
  have v (k) (e : k ≤ m) (a : ∀ j < k, q j = 0) :
      0 < bump q m d k ↔ 0 < q k := by
    rcases lt_or_eq_of_le e with t|rfl
    · rw [u _ t]
    have p : q k ≠ 0 := fun z => h (fun i hi => if e : i = k then e.symm ▸ z else a i (by omega))
    simpa [bump] using w p
  constructor
  · rintro ⟨i,t,x,y⟩
    have b : ∀ j < i, q j = 0 := fun j hj => (u j (hj.trans_le t)).symm.trans (y j hj)
    exact ⟨i,by omega,(v i t b).mp x,b⟩
  rintro ⟨i,t,x,y⟩
  have b : i ≤ m := by by_contra! z; exact h fun j hj => y j (by omega)
  exact ⟨i,b,(v i b y).mpr x,fun j hj => (u j (hj.trans_le b)).trans (y j hj)⟩

lemma logBracket (q : ℕ → ℝ) (m : ℕ) {d : ℝ} (p : 0 < d) :
    ∀ᶠ n in atTop, 0 ≤ logTerms (bump q m d) m n ∧
      logTerms (bump q m d) m n ≤ logTerms q (m+1) n ∧
      logTerms q (m+1) n ≤ logTerms (bump q m (-d)) m n := by
  have t (i : ℕ) : Tendsto (fun n : ℕ => p106_l63 i n) atTop atTop := by
    induction i with
    | zero => exact tendsto_natCast_atTop_atTop
    | succ i ih =>
      simpa only [Function.comp_def,p106_l63,Function.iterate_succ_apply'] using tendsto_log_atTop.comp ih
  have bound (r : ℝ) : ∀ᶠ n : ℕ in atTop, p106_l63 (m+1) n ^ r ≤ p106_l63 m n ^ d := by
    filter_upwards [(t m).eventually ((isLittleO_log_rpow_rpow_atTop r p).bound one_pos),
      (t (m+1)).eventually (eventually_ge_atTop 1),(t m).eventually (eventually_ge_atTop 1)]
      with n hn e f
    have g : p106_l63 (m+1) n = log (p106_l63 m n) := by
      exact Function.iterate_succ_apply' _ _ _
    simpa [← g,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos (one_pos.trans_le e) r),
      abs_of_pos (rpow_pos_of_pos (one_pos.trans_le f) d)] using hn
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (logFloor (m+1)),
    bound (q (m+1)+1),bound (-(q (m+1)+1))] with n hn u v
  have z (i) (hi : i ≤ m+1) : 0 < p106_l63 i n := one_pos.trans_le (hn i hi)
  have a : 0 < denominator q (m+1) n := Finset.prod_pos fun i hi =>
    rpow_pos_of_pos (z i (Finset.mem_range.mp hi).le) _
  have e (s : ℝ) : denominator (bump q m s) (m+1) n =
      denominator q (m+1) n * p106_l63 m n ^ s := by
    have k : denominator (bump q m s) m n = denominator q m n := by
      apply Finset.prod_congr rfl
      intro i hi; simp [bump,(Finset.mem_range.mp hi).ne]
    rw [denominator,Finset.prod_range_succ,← denominator,k,denominator,denominator,
      Finset.prod_range_succ,show bump q m s m + 1 = q m+1+s by simp [bump]; ring,
      rpow_add (z m (by omega)),mul_assoc]
  have i := z m (by omega)
  have j := z (m+1) le_rfl
  rw [rpow_neg j.le,inv_le_iff_one_le_mul₀ (by positivity)] at v
  have k : denominator q (m+1+1) n = denominator q (m+1) n*p106_l63 (m+1) n^(q (m+1)+1) :=
    Finset.prod_range_succ _ _
  unfold logTerms
  rw [e,e,k,rpow_neg i.le]
  refine ⟨by positivity,one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left u a.le),
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ a.le)⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  simpa [mul_comm] using v

-- @241:3-9 FirstNonzeroLogExponentCriterion
theorem exercise_4_3_16 (m : ℕ) (q : ℕ → ℝ) :
    seriesConv (logTerms q m) ↔ decides q m := by
  induction m generalizing q with
  | zero => simpa [decides] using oneLogLevel 0 q (by simp)
  | succ m ih =>
    by_cases h : ∀ j < m+1, q j = 0
    · rw [oneLogLevel _ _ h]
      refine ⟨fun t => ⟨_,le_rfl,t,h⟩,?_⟩
      rintro ⟨k,e,w,_⟩
      rcases lt_or_eq_of_le e with u|rfl
      · exact False.elim (w.ne' (h k u))
      exact w
    let d := if q m = 0 then 1 else |q m|/2
    have p : 0 < d := by unfold d; split <;> positivity
    have w (s) (e : s = d ∨ s = -d) :
        seriesConv (logTerms (bump q m s) m) ↔ decides q (m+1) := by
      apply (ih _).trans
      apply earlierDecision q m h
      intro u
      rcases e with rfl|rfl <;> simp only [d,if_neg u] <;>
        rcases u.lt_or_gt with a|a <;>
        (first | rw [abs_of_neg a] | rw [abs_of_pos a]) <;> constructor <;> intro <;> linarith
    have k := logBracket q m p
    exact ⟨fun t => (w d (.inl rfl)).mp (eventualCompare (k.mono fun _ e => ⟨e.1,e.2.1⟩) t),
      fun t => eventualCompare (k.mono fun _ e => ⟨e.1.trans e.2.1,e.2.2⟩)
        ((w _ (.inr rfl)).mpr t)⟩

abbrev FirstNonzeroLogExponentCriterion := @exercise_4_3_16 -- 241:3-9

end Trench.IntroductionToRealAnalysis.Chapter04
