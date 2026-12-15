import Bridger.RealAnalysisConstructive.Chapter04.Moduli

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set

variable {f g : ℝ → ℝ} {S T : Set ℝ} {d e r K L : ℝ}

theorem p159_l05 (a b c d : ℝ) : |a+b-(c+d)| ≤ |a-c|+|b-d| := by
  rw [show a+b-(c+d) = (a-c)+(b-d) by ring]; exact abs_add_le _ _

theorem p159_l24 (h : Radius f S (e/2) d) (k : Radius g S (e/2) r) :
    Radius (fun x => f x+g x) S e (min d r) := by
  refine ⟨lt_min h.1 k.1,fun x i y j t => (p159_l05 _ _ _ _).trans ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp t
  linarith [h.2 x i y j u,k.2 x i y j v]

theorem proposition_4_1_11_1 (h : UC f S) (k : UC g S) : UC (fun x => f x+g x) S := by
  intro e p
  obtain ⟨_,u⟩ := h _ (half_pos p)
  obtain ⟨_,v⟩ := k _ (half_pos p)
  exact ⟨_,p159_l24 u v⟩

theorem proposition_4_1_11_2 (h : UC f S) (c : ℝ) : UC (fun x => c*f x) S := by
  intro e p
  obtain ⟨d,q,r⟩ := h (e/(|c|+1)) (by positivity)
  refine ⟨d,q,fun x i y j t => ?_⟩
  rw [← mul_sub,abs_mul]
  nlinarith [(le_div_iff₀ (by positivity : 0 < |c|+1)).mp (r x i y j t),abs_nonneg (f x-f y)]

abbrev exercise_4_1_2_multiple := @proposition_4_1_11_2
theorem exercise_4_1_2_difference (h : UC f S) (k : UC g S) : UC (fun x => f x-g x) S := by
  simpa only [neg_one_mul,sub_eq_add_neg] using proposition_4_1_11_1 h (proposition_4_1_11_2 k (-1))

theorem proposition_4_1_12_corrected (h : UC f S) (k : UC g T) (m : MapsTo g T S) :
    UC (f ∘ g) T := by
  intro e p
  obtain ⟨d,q,r⟩ := h e p
  obtain ⟨b,u,v⟩ := k _ (half_pos q)
  exact ⟨b,u,fun x i y j t => r _ (m i) _ (m j) ((v x i y j t).trans_lt (half_lt_self q))⟩

theorem proposition_4_1_12_counterexample :
    UC (fun x => x) univ ∧ UC (fun x => x^2) (Icc 0 1) ∧
    MapsTo (fun x : ℝ => x^2) (Icc 0 1) univ ∧
    ¬ UC ((fun x => x) ∘ (fun x => x^2)) univ :=
  ⟨example_4_1_10_id _,squareUC _ _,fun _ _ => trivial,example_4_1_10⟩

theorem p159_l35_counterexample :
    Radius (fun x => 2*x) ({0,1} : Set ℝ) 1 1 ∧
    Radius (fun x => 2*x) ({0,1/2} : Set ℝ) 1 1 ∧
    MapsTo (fun x => 2*x) ({0,1/2} : Set ℝ) {0,1} ∧
    ¬ Radius (fun x => 2*(2*x)) ({0,1/2} : Set ℝ) 1 1 := by
  refine ⟨⟨one_pos,?_⟩,⟨one_pos,?_⟩,?_,?_⟩
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro x (rfl|rfl) y (rfl|rfl) <;> norm_num
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro x (rfl|rfl) y (rfl|rfl) <;> norm_num
  · intro x i; simp only [mem_insert_iff,mem_singleton_iff] at *
    rcases i with rfl|rfl <;> norm_num
  · intro h; have := h.2 0 (by simp) (1/2) (by simp) (by norm_num); norm_num at this

theorem p159_l35_corrected (h : Radius f S e d) (m : MapsTo g T S) (p : 0 < r)
    (k : ∀ x ∈ T, ∀ y ∈ T, |x-y| < r → |g x-g y| < d) :
    Radius (f ∘ g) T e r :=
  ⟨p,fun x i y j t => h.2 _ (m i) _ (m j) (k x i y j t)⟩

def definition_4_1_13 (f : ℝ → ℝ) (S : Set ℝ) := ∃ K, ∀ x ∈ S, |f x| < K
abbrev Bdd := definition_4_1_13
def definition_4_1_14 (f : ℝ → ℝ) (S : Set ℝ) := ∃ L > 0, ∀ x ∈ S, L < |f x|
abbrev Away := definition_4_1_14

theorem exercise_4_1_7_hint (a b c d : ℝ) :
    |a*b-c*d| ≤ |a-c| * |b|+|b-d| * |c| := by
  rw [show a*b-c*d = (a-c)*b+(b-d)*c by ring,← abs_mul,← abs_mul]
  exact abs_add_le _ _

theorem proposition_4_1_15_1 (h : UC f S) (k : UC g S) (a : Bdd f S) (b : Bdd g S) :
    UC (fun x => f x*g x) S := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  intro e p
  obtain ⟨d,q,r⟩ := h (e/2/(|B|+1)) (by positivity)
  obtain ⟨s,w,z⟩ := k (e/2/(|A|+1)) (by positivity)
  refine ⟨min d s,lt_min q w,fun x i y j t => (exercise_4_1_7_hint _ _ _ _).trans ?_⟩
  obtain ⟨l,m⟩ := lt_min_iff.mp t
  have h₁ := (le_div_iff₀ (by positivity : 0 < |B|+1)).mp (r x i y j l)
  have h₂ := (le_div_iff₀ (by positivity : 0 < |A|+1)).mp (z x i y j m)
  apply le_trans (b := e/2+e/2) _ (by linarith)
  exact add_le_add ((mul_le_mul_of_nonneg_left (by linarith [v x i,le_abs_self B] :
    |g x| ≤ |B|+1) (abs_nonneg _)).trans h₁)
    ((mul_le_mul_of_nonneg_left (by linarith [u y j,le_abs_self A] :
      |f y| ≤ |A|+1) (abs_nonneg _)).trans h₂)

theorem p160_l05 {x y : ℝ} (p : 0 < L) (h : L < |x|) (k : L < |y|) :
    |1/x-1/y| ≤ |x-y|/L^2 := by
  have u := abs_pos.mp (p.trans h)
  have v := abs_pos.mp (p.trans k)
  rw [show 1/x-1/y = (y-x)/(x*y) by field_simp <;> ring,abs_div,abs_mul,abs_sub_comm]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by rw [sq]; exact mul_le_mul h.le k.le p.le (abs_nonneg _))

theorem proposition_4_1_15_2 (h : UC g S) (a : Away g S) : UC (fun x => 1/g x) S := by
  obtain ⟨L,p,u⟩ := a
  intro e t
  obtain ⟨d,q,r⟩ := h (L^2*e) (by positivity)
  refine ⟨d,q,fun x i y j w => (p160_l05 p (u x i) (u y j)).trans ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < L^2),mul_comm]; exact r x i y j w

theorem p160_l36 :
    UC (fun x => x) univ ∧ ¬ UC (fun x => x*x) univ :=
  ⟨example_4_1_10_id _,by simpa [sq] using example_4_1_10⟩

theorem p159_l43 : ¬ Bdd (fun x => x) univ := fun h =>
  p160_l36.2 (proposition_4_1_15_1 p160_l36.1 p160_l36.1 h h)

theorem p160_l39 :
    UC (fun x => x) (Ici 1) ∧ UC (fun x => 1/x) (Ici 1) ∧
    ¬ Bdd (fun x => x) (Ici 1) ∧ UC (fun x => x*(1/x)) (Ici 1) := by
  refine ⟨example_4_1_10_id _,proposition_4_1_15_2 (example_4_1_10_id _)
    ⟨1/2,by norm_num,fun x (i : 1 ≤ x) => by linarith [le_abs_self x]⟩,?_,?_⟩
  · rintro ⟨K,h⟩
    exact (h (max K 1) (show 1 ≤ max K 1 from le_max_right _ _)).not_ge ((le_max_left _ _).trans (le_abs_self _))
  · apply replaceUC (constantUC 1 _)
    intro x i; have hx : 0 < x := zero_lt_one.trans_le i
    field_simp

theorem p160_l41 {q : ℝ} (p : 0 < q) :
    UC (fun x => x) (Ioc 0 q) ∧ ¬ Away (fun x => x) (Ioc 0 q) ∧
    ¬ UC (fun x => 1/x) (Ioc 0 q) := by
  refine ⟨example_4_1_10_id _,?_,?_⟩
  · rintro ⟨L,u,v⟩
    have h := v (min L q) ⟨lt_min u p,min_le_right _ _⟩
    rw [abs_of_pos (lt_min u p)] at h; exact h.not_ge (min_le_left _ _)
  · intro h
    obtain ⟨d,u,v⟩ := h 1 one_pos
    let x := min (min q d) (1/2)
    have a : 0 < x := by unfold x; positivity
    have b : x ≤ q := (min_le_left _ _).trans (min_le_left _ _)
    have c : x ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    have t := (abs_le.mp (v (x/2) ⟨half_pos a,by linarith⟩ x ⟨a,b⟩
      (abs_lt.mpr ⟨by linarith,by linarith⟩))).2
    rw [show 1/(x/2)-1/x = 1/x by field_simp; ring] at t
    linarith [(div_le_iff₀ a).mp t,show x ≤ 1/2 from min_le_right _ _]

theorem p160_l44 : UC (fun x => 1/x) (Ici 1) ∧ ¬ Away (fun x => 1/x) (Ici 1) ∧
    UC (fun x => 1/(1/x)) (Ici 1) := by
  refine ⟨p160_l39.2.1,?_,by simpa using example_4_1_10_id (Ici 1)⟩
  rintro ⟨L,p,u⟩
  have t := u (max 1 (1/L)) (show 1 ≤ max 1 (1/L) from le_max_left _ _)
  rw [abs_of_pos (by positivity)] at t
  have b := one_div_le_one_div_of_le (by positivity : 0 < 1/L) (le_max_right 1 _)
  exact t.not_ge (by simpa using b)

abbrev SumTriangle := @p159_l05
abbrev HalfErrorMinimum := @p159_l24
abbrev SumUniform := @proposition_4_1_11_1
abbrev ScalarUniform := @proposition_4_1_11_2
abbrev ScalarExercise := @exercise_4_1_2_multiple
abbrev DifferenceUniform := @exercise_4_1_2_difference
abbrev CompositionDomain := @proposition_4_1_12_corrected
abbrev WrongCompositionSet := @proposition_4_1_12_counterexample
abbrev RadiusEqualityFailure := @p159_l35_counterexample
abbrev StrictInnerControl := @p159_l35_corrected
abbrev StrictBound := @definition_4_1_13
abbrev UniformPositiveSeparation := @definition_4_1_14
abbrev ProductSplit := @exercise_4_1_7_hint
abbrev BoundedProduct := @proposition_4_1_15_1
abbrev ReciprocalEstimate := @p160_l05
abbrev ReciprocalUniform := @proposition_4_1_15_2
abbrev ProductFailure := @p160_l36
abbrev IdentityUnbounded := @p159_l43
abbrev UnboundedFactor := @p160_l39
abbrev ReciprocalFailure := @p160_l41
abbrev NoLowerBoundNeeded := @p160_l44
end
end Bridger.RealAnalysisConstructive.Chapter04
