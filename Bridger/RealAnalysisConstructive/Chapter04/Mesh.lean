import Bridger.RealAnalysisConstructive.Chapter04.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter01 Chapter02

variable {a b x d e : ℝ} {f g : ℝ → ℝ}

theorem lemma_4_1_18 (u : ℕ → ℝ) (n : ℕ) (p : 0 < d)
    (h : ∀ i < n, u i < u (i+1)) (m : ∀ i < n, u (i+1)-u i < d)
    (i : x ∈ Icc (u 0) (u n)) : ∃ k ≤ n, |x-u k| < d := by
  simpa only [realLe,realLt,valAbs,valSub,name_val] using
    lemma_1_6_12 (fun j => name (u j)) n (X := name x) (E := name d)
      (by simpa [realLt] using p) (fun j t => by simpa [realLt] using h j t)
      (fun j t => by simpa [realLt] using m j t) (by simpa [realLe] using i.1)
      (by simpa [realLe] using i.2)

theorem p161_l13_counterexample :
    (∀ i : ℕ, i < 3 → (i:ℝ)+1-i < 2) ∧ (0:ℝ) < 3 ∧ ¬ (2:ℝ) < 0 ∧
    ¬ |(0:ℝ)-2| < 2 ∧ ¬ |(0:ℝ)-3| < 2 := by norm_num

theorem p161_l13_corrected (u : ℕ → ℝ) (n : ℕ) (p : 0 < d)
    (m : ∀ i < n, u (i+1)-u i < d) (l : u 0 ≤ x) (r : x ≤ u n) :
    ∃ k ≤ n, |x-u k| < d := by
  induction n with
  | zero => exact ⟨0,le_rfl,by rw [le_antisymm r l,sub_self,abs_zero]; exact p⟩
  | succ n ih =>
    have alt := lemma_1_6_10 (A := name (u n-d)) (B := name (u n))
      (by simpa [realLt] using (sub_lt_self (u n) p)) (name x)
    simp only [realLt,name_val] at alt
    rcases alt with h|h
    · exact ⟨n,by omega,abs_lt.mpr ⟨by linarith,by linarith [m n (by omega)]⟩⟩
    · obtain ⟨k,s,t⟩ := ih (fun j q => m j (by omega)) h.le
      exact ⟨k,by omega,t⟩

theorem lemma_4_1_19 (F : ℕ → ℝ) (n : ℕ) (p : 0 < e) :
    ∃ k ≤ n, ∃ l ≤ n, ∀ j ≤ n, F k < F j+e ∧ F j-e < F l := by
  simpa only [realLt,valAdd,valSub,name_val] using
    lemma_1_6_13 (fun i => name (F i)) n (E := name e) (by simpa [realLt] using p)

def grid (a b : ℝ) (n i : ℕ) := a+i*((b-a)/n)

theorem p161_l26 (o : a ≤ b) (q : 0 < d) :
    ∃ n : ℕ, 0 < n ∧ (b-a)/n < d ∧
    (∀ i ≤ n, grid a b n i ∈ Icc a b) ∧
    ∀ x ∈ Icc a b, ∃ i ≤ n, |x-grid a b n i| < d := by
  obtain ⟨n,t⟩ := exists_nat_gt ((b-a)/d)
  have r := sub_nonneg.mpr o
  have u : (0:ℝ) < n := lt_of_le_of_lt (by positivity) t
  have w : (b-a)/n < d := by rw [div_lt_iff₀ u,mul_comm]; exact (div_lt_iff₀ q).mp t
  have last : grid a b n n = b := by unfold grid; field_simp; ring
  refine ⟨n,by exact_mod_cast u,w,?_,?_⟩
  · intro i s
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_trans (b := grid a b n n) (by unfold grid; gcongr) last.le
  · intro x i
    apply p161_l13_corrected _ n q
    · intro j _
      unfold grid; push_cast; linarith
    · simpa [grid] using i.1
    · rw [last]; exact i.2

theorem proposition_4_1_17 (o : a ≤ b) (h : UC f (Icc a b)) (p : 0 < e) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, ∀ x ∈ Icc a b, f u-e ≤ f x ∧ f x ≤ f v+e := by
  obtain ⟨d,q,r⟩ := h _ (half_pos p)
  obtain ⟨n,_,_,m,z⟩ := p161_l26 o q
  obtain ⟨k,s,l,t,w⟩ := lemma_4_1_19 (fun i => f (grid a b n i)) n (half_pos p)
  refine ⟨_,m k s,_,m l t,fun x i => ?_⟩
  obtain ⟨j,u,v⟩ := z x i
  obtain ⟨u₁,u₂⟩ := abs_le.mp (r x i _ (m j u) v)
  obtain ⟨v₁,v₂⟩ := w j u
  constructor <;> linarith

theorem corollary_4_1_20 (h : UC f (Icc a b)) :
    ∃ K, ∀ x ∈ Icc a b, |f x| ≤ K := by
  rcases le_or_gt a b with o|o
  · obtain ⟨u,_,v,_,r⟩ := proposition_4_1_17 o h one_pos
    refine ⟨max (1-f u) (f v+1),fun x i => abs_le.mpr ⟨?_,(r x i).2.trans (le_max_right _ _)⟩⟩
    linarith [(r x i).1,le_max_left (1-f u) (f v+1)]
  · exact ⟨0,fun _ i => (o.not_ge (i.1.trans i.2)).elim⟩

lemma closedBdd (h : UC f (Icc a b)) : Bdd f (Icc a b) := by
  obtain ⟨K,t⟩ := corollary_4_1_20 h
  exact ⟨K+1,fun x i => (t x i).trans_lt (lt_add_one _)⟩

theorem proposition_4_1_21 (o : a < b) (h : UC f (Icc a b))
    (i : x ∈ Icc a b) (p : 0 < f x) :
    ∃ c d, c < d ∧ Icc c d ⊆ Icc a b ∧ x ∈ Icc c d ∧ Away f (Icc c d) := by
  obtain ⟨r,q,k⟩ := remark_4_1_5 h (half_pos p)
  have sub : Icc (max a (x-r/2)) (min b (x+r/2)) ⊆ Icc a b :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  refine ⟨_,_,max_lt (lt_min o (by linarith [i.1])) (lt_min (by linarith [i.2])
    (by linarith)),sub,⟨max_le i.1 (by linarith),le_min i.2 (by linarith)⟩,
    _,half_pos p,fun y j => ?_⟩
  have t := k x i y (sub j) (abs_lt.mpr
    ⟨by linarith [(le_min_iff.mp j.2).2],by linarith [(max_le_iff.mp j.1).2]⟩)
  linarith [(abs_lt.mp t).2,le_abs_self (f y)]

abbrev exercise_4_1_11 := @proposition_4_1_21
abbrev exercise_4_1_7 := @proposition_4_1_15_1
theorem exercise_4_1_7_closed (h : UC f (Icc a b)) (k : UC g (Icc a b)) :
    UC (fun x => f x*g x) (Icc a b) :=
  proposition_4_1_15_1 h k (closedBdd h) (closedBdd k)

theorem corollary_4_1_16_poly {S : Set ℝ} (s : S ⊆ Icc a b) (P : Polynomial ℝ) :
    UC (fun x => P.eval x) S := by
  apply restrictUC _ s
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.eval_C]; exact constantUC a _
  | add P Q h k => simpa only [Polynomial.eval_add] using proposition_4_1_11_1 h k
  | monomial n a h =>
    simpa only [pow_succ,← mul_assoc,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C] using exercise_4_1_7_closed h (example_4_1_10_id _)

theorem corollary_4_1_16_rat {S : Set ℝ} (s : S ⊆ Icc a b) (P Q : Polynomial ℝ)
    (h : Away (fun x => Q.eval x) S) : UC (fun x => P.eval x/Q.eval x) S := by
  have u := corollary_4_1_16_poly (Subset.rfl : Icc a b ⊆ Icc a b) P
  obtain ⟨K,k⟩ := closedBdd u
  have w : Bdd (fun x => 1/Q.eval x) S := by
    obtain ⟨L,p,t⟩ := h
    refine ⟨1/L,fun x i => ?_⟩
    rw [abs_div,abs_one]; exact one_div_lt_one_div_of_lt p (t x i)
  simpa only [div_eq_mul_inv,one_mul] using proposition_4_1_15_1 (restrictUC u s)
    (proposition_4_1_15_2 (corollary_4_1_16_poly s Q) h) ⟨K,fun x i => k x (s i)⟩ w

abbrev MeshCover := @lemma_4_1_18
abbrev LastIndexFailure := @p161_l13_counterexample
abbrev FirstCrossing := @p161_l13_corrected
abbrev ApproximateFiniteExtrema := @lemma_4_1_19
abbrev EqualMesh := @p161_l26
abbrev UniformApproximateExtrema := @proposition_4_1_17
abbrev ClosedIntervalBound := @corollary_4_1_20
abbrev LocalPositiveLowerBound := @proposition_4_1_21
abbrev PositiveNeighborhoodExercise := @exercise_4_1_11
abbrev ProductExercise := @exercise_4_1_7
abbrev ClosedIntervalProduct := @exercise_4_1_7_closed
abbrev PolynomialUniform := @corollary_4_1_16_poly
abbrev RationalUniform := @corollary_4_1_16_rat
end
end Bridger.RealAnalysisConstructive.Chapter04
