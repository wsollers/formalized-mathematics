import Bridger.RealAnalysisConstructive.Chapter01.Roots

namespace Bridger.RealAnalysisConstructive.Chapter01
variable {q x : ℚ}

theorem p056_l28 (h : 0 < q) (p : 0 < x) (a : x^2 ≤ q) : q ≤ (q/x)^2 := by
  rw [div_pow,le_div_iff₀ (by positivity),sq q]
  exact mul_le_mul_of_nonneg_left a h.le

def avgQ (q x : ℚ) := (x+q/x)/2
def nextQ (q x : ℚ) := q/avgQ q x
def lowerRoot (q : ℚ) : ℕ → ℚ
  | 0 => min 1 q
  | n+1 => nextQ q (lowerRoot q n)
def rootBox (q : ℚ) (n : ℕ) := spanQ (lowerRoot q n) (q/lowerRoot q n)
def gapQ (q x : ℚ) := q/x-x

theorem p056_l39 (h : 0 < q) (p : 0 < x) :
    let y := avgQ q x
    x - (x^2-q)/(2*x) = y ∧ y^2-q = gapQ q x ^ 2/4 ∧
    q/nextQ q x = y ∧ gapQ q (nextQ q x) = gapQ q x ^ 2/(4*y) := by
  have u : 0 < avgQ q x := by unfold avgQ; positivity
  have v : q/nextQ q x = avgQ q x := by unfold nextQ; field_simp
  have t : avgQ q x ^ 2 - q = gapQ q x ^ 2/4 := by unfold avgQ gapQ; field_simp; ring
  refine ⟨by unfold avgQ; field_simp; ring,t,v,?_⟩
  rw [gapQ,v,nextQ]; field_simp; linarith

lemma rootStep (h : 0 < q) (p : 0 < x) : 0 < nextQ q x ∧ nextQ q x ^ 2 ≤ q := by
  have u : 0 < avgQ q x := by unfold avgQ; positivity
  refine ⟨by unfold nextQ; positivity,?_⟩
  unfold nextQ
  rw [div_pow,div_le_iff₀ (by positivity),sq q]
  exact mul_le_mul_of_nonneg_left (by nlinarith [(p056_l39 h p).2.1,sq_nonneg (gapQ q x)]) h.le

lemma lowerFacts (h : 0 < q) (n : ℕ) : 0 < lowerRoot q n ∧ lowerRoot q n ^ 2 ≤ q := by
  induction n with
  | zero =>
    refine ⟨lt_min one_pos h,?_⟩
    rw [lowerRoot]; rcases le_total 1 q with a|a
    · simpa [min_eq_left a]
    · rw [min_eq_right a]; nlinarith
  | succ n ih => exact rootStep h ih.1
lemma rootEnds (h : 0 < q) (n : ℕ) :
    (rootBox q n).fst = lowerRoot q n ∧ (rootBox q n).snd = q/lowerRoot q n := by
  obtain ⟨p,a⟩ := lowerFacts h n
  have b := (le_div_iff₀ p).mpr (show lowerRoot q n * lowerRoot q n ≤ q by nlinarith)
  exact ⟨min_eq_left b,max_eq_right b⟩
lemma rootWidth (h : 0 < q) (n : ℕ) : width (rootBox q n) = gapQ q (lowerRoot q n) := by
  rw [width,(rootEnds h n).1,(rootEnds h n).2]; rfl

theorem exercise_1_3_11 (h : 0 < q) : good (Set.range (rootBox q)) := by
  have step (n : ℕ) : width (rootBox q (n+1)) ≤ width (rootBox q n)/2 := by
    have p := (lowerFacts h n).1
    have t := (p056_l39 h p).2.2.1
    have a := (lowerFacts h (n+1)).2
    have b := (le_div_iff₀ p).mpr (by nlinarith [(lowerFacts h n).2] :
      lowerRoot q n * lowerRoot q n ≤ q)
    have u : lowerRoot q n ≤ nextQ q (lowerRoot q n) := by
      unfold nextQ; rw [le_div_iff₀ (by unfold avgQ; positivity)]
      unfold avgQ; field_simp; nlinarith [(lowerFacts h n).2]
    rw [rootWidth h,rootWidth h,lowerRoot,gapQ,t,gapQ]
    unfold avgQ; linarith
  constructor
  · intro e he
    let W := width (rootBox q 0)+1
    have w : 0 < W := by unfold W; linarith [width_nn (rootBox q 0)]
    obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (div_pos he w) (show (1:ℚ)/2 < 1 by norm_num)
    have a (m : ℕ) : width (rootBox q m) ≤ (1/2)^m*W := by
      induction m with
      | zero => simp [W]
      | succ m ih => rw [pow_succ]; linarith [step m]
    exact ⟨_,⟨n,rfl⟩,(a n).trans_lt ((lt_div_iff₀ w).mp k)⟩
  · have cmp (n m : ℕ) : (rootBox q n).fst ≤ (rootBox q m).snd := by
      rw [(rootEnds h n).1,(rootEnds h m).2]
      obtain ⟨p,a⟩ := lowerFacts h n; obtain ⟨t,b⟩ := lowerFacts h m
      have u := p056_l28 h t b
      nlinarith [div_pos h t]
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩; exact proposition_1_2_2.mpr ⟨cmp n m,cmp m n⟩

theorem p056_l53_counterexample : ¬ (1:ℚ) ≤ (1/16)/1 := by norm_num
theorem p056_l53_corrected (h : 0 < q) : rootBox q 0 = spanQ 1 q ∧ avgQ q (lowerRoot q 0) = avgQ q 1 := by
  rcases le_total 1 q with t|t
  · simp [rootBox,lowerRoot,min_eq_left t]
  · simp [rootBox,lowerRoot,avgQ,min_eq_right t,spanQ,div_self h.ne',max_eq_left t,
      min_eq_left t,max_eq_right t,add_comm]
theorem p056_l56_counterexample :
    width (rootBox (1/16) 2) > width (rootBox (1/16) 1)^2/2 := by decide +kernel
theorem p056_l56_corrected (h : 0 < q) (p : 0 < x) (a : 1/2 ≤ avgQ q x) :
    gapQ q (nextQ q x) ≤ gapQ q x ^ 2/2 := by
  rw [(p056_l39 h p).2.2.2]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
theorem p056_l57 (L : ℕ → ℚ) (p : ∀ n, 0 ≤ L n) (a : L 0 < 1/2)
    (s : ∀ n, L (n+1) ≤ L n ^2/2) (n : ℕ) : L n < (1/2)^(2^n : ℕ) := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [pow_succ, pow_mul]
    nlinarith [s n,p n]

theorem exercise_1_4_4 (h : 0 < q) : good (Set.range (rootBox q)) ∧
    (∀ n, ((rootBox q n).fst : ℝ) ≤ Real.sqrt q ∧ Real.sqrt q ≤ ((rootBox q n).snd : ℝ)) ∧
    (rootBox 5 0).toProd = (1,5) ∧ (rootBox 5 1).toProd = (5/3,3) ∧
    (rootBox 5 2).toProd = (15/7,7/3) ∧ (rootBox 5 3).toProd = (105/47,47/21) := by
  refine ⟨exercise_1_3_11 h,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro n
  rw [(rootEnds h n).1,(rootEnds h n).2]
  obtain ⟨p,a⟩ := lowerFacts h n
  have u : (0:ℝ) < q := by exact_mod_cast h
  have v : (0:ℝ) < ((q/lowerRoot q n : ℚ) : ℝ) := by exact_mod_cast div_pos h p
  have t : (lowerRoot q n : ℝ)^2 ≤ q := by exact_mod_cast a
  have b : (q:ℝ) ≤ ((q/lowerRoot q n : ℚ) : ℝ)^2 := by exact_mod_cast p056_l28 h p a
  constructor <;> nlinarith [Real.sq_sqrt u.le,Real.sqrt_nonneg (q:ℝ)]

abbrev ReciprocalSquare := @p056_l28
abbrev NewtonIdentity := @p056_l39
abbrev DivideAverageFamily := @exercise_1_3_11
abbrev UnsortedInitial := @p056_l53_counterexample
abbrev QuadraticConstantFails := @p056_l56_counterexample
abbrev ConditionalQuadratic := @p056_l56_corrected
abbrev RepeatedSquaring := @p056_l57
abbrev NewtonRootLimit := @exercise_1_4_4

abbrev SortedStart := @p056_l53_corrected

end Bridger.RealAnalysisConstructive.Chapter01
