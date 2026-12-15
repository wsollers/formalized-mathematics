import Bridger.RealAnalysisConstructive.Chapter07.PowerDerivatives
import Bridger.RealAnalysisConstructive.Chapter07.Fourier

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03
variable {s t : SeqR} {x R L a : ℝ} {m : ℕ → ℕ}

def definition_7_3_17 (s t : SeqR) := ∃ m : ℕ → ℕ, StrictMono m ∧ t = s ∘ m

theorem example_7_3_18_1 : definition_7_3_17 harm (fun n => 1/((n+1:ℝ)^2)) := by
  refine ⟨fun n => (n+1)^2-1,strictMono_nat_of_lt_succ (fun n => ?_),funext fun n => ?_⟩
  · change (n+1)^2-1 < (n+1+1)^2-1
    have : 0 < (n+1)^2 := by positivity
    have : (n+1)^2 < (n+1+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  simp [harm,Nat.cast_sub (by exact Nat.one_le_of_lt (by positivity) : 1 ≤ (n+1)^2)] <;> ring

theorem example_7_3_18_2 : definition_7_3_17 harm (fun n => 1/(2*n+1:ℝ)) :=
  ⟨fun n => 2*n,fun _ _ i => by dsimp; omega,by ext n; simp [harm]⟩

theorem example_7_3_18_3_counterexample : (3:ℤ)<4 ∧ (4:ℤ)^2-6*4+1 < 0 := by norm_num

theorem example_7_3_18_3_corrected :
    let q := fun k : ℤ => k^2-6*k+1
    [q 1,q 2,q 3,q 4,q 5,q 6] = [-4,-7,-8,-7,-4,1] ∧
    ¬StrictMono q ∧ (∀ n : ℕ, 0 < q (n+6)) ∧ StrictMono (fun n : ℕ => q (n+6)) := by
  intro q
  exact ⟨by norm_num [q],fun h => by have := h (by norm_num : (1:ℤ)<2); norm_num [q] at this,
    fun n => by unfold q; nlinarith,strictMono_nat_of_lt_succ fun n => by unfold q; push_cast; nlinarith⟩

theorem example_7_3_18_4 :
    let m := fun n : ℕ => if Even n then 0 else n
    ¬StrictMono m ∧ ¬Lim (harm ∘ m) 0 := by
  intro m
  refine ⟨fun h => by have := h (by decide : 1 < (2:ℕ)); norm_num [m] at this,fun h => ?_⟩
  have k := h.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  have l : Lim ((harm ∘ m) ∘ fun n => 2*n) 1 :=
    tendsto_const_nhds.congr fun n => by simp [m,harm]
  exact one_ne_zero (tendsto_nhds_unique l k)

theorem remark_7_3_19 (k : definition_7_3_17 s t) (h : Lim s L) : Lim t L := by
  obtain ⟨m,d,rfl⟩ := k; exact h.comp d.tendsto_atTop

lemma undoRoot (s : SeqR) {n : ℕ} (p : 0 < n) : root s n ^ n = |s n| := by
  rw [root,one_div,rpow_inv_natCast_pow (abs_nonneg _) p.ne']

theorem proposition_7_3_20 (p : 0 < R) (h : Inside s R) (k : StrictMono m)
    (l : Lim (root s ∘ m) L) : L ≤ 1/R := by
  by_contra! z
  obtain ⟨b,q,r⟩ := exists_between z
  have w := (theorem_7_3_8 s p).2.1.mpr h _ (sub_pos.mpr q)
  obtain ⟨n,t,j,a⟩ := ((l.eventually (lt_mem_nhds r)).and
    (k.tendsto_atTop.eventually (w.and (eventually_gt_atTop 0)))).exists
  rw [add_sub_cancel] at j
  exact j.not_gt (by rw [← undoRoot s a]; exact pow_lt_pow_left₀ t ((by positivity : 0 ≤ 1/R).trans q.le) a.ne')

theorem corollary_7_3_21 (p : 0 < R) (h : Inside s R) (k : StrictMono m)
    (l : Lim (root s ∘ m) L) (q : 0 < L) : R ≤ 1/L := by
  rw [le_div_iff₀ q,mul_comm]; exact (le_div_iff₀ p).mp (proposition_7_3_20 p h k l)

lemma limitGrowth (h : Lim (root s) L) : coeffBound s L := by
  intro e q
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right L q)),eventually_gt_atTop 0] with n i p
  rw [← undoRoot s p]
  exact pow_le_pow_left₀ (by unfold root; positivity) i.le _

theorem corollary_7_3_22 (h : Lim (root s) L) (q : 0 < L) : Inside s (1/L) :=
  p259_l20 (by positivity) (by simpa using limitGrowth h)

def definition_7_3_23 (s : SeqR) (R : ℝ) :=
  IsGreatest {r | 0 < r ∧ Inside s r} R
abbrev Rad := definition_7_3_23

theorem remark_7_3_24_1 (h : Rad s R) (p : 0 ≤ a) (q : a < R) :
    US (term s) (Icc (-a) a) ∧ US (mags (term s)) (Icc (-a) a) := by
  obtain ⟨b,l,r⟩ := exists_between q
  exact theorem_7_3_7_1 (h.1.2 b (by rwa [abs_of_pos (p.trans_lt l)])) p (l.trans_le (le_abs_self b))

theorem remark_7_3_24_2 (h : Rad s R) (p : R < |x|) : ¬Conv (terms s x) :=
  fun k => p.not_ge (h.2 ⟨h.1.1.trans p,fun _ i => (diskAt k i).1⟩)

theorem corollary_7_3_25 (h : Lim (root s) L) (q : 0 < L) : Rad s (1/L) :=
  ⟨⟨by positivity,corollary_7_3_22 h q⟩,fun _ i => corollary_7_3_21 i.1 i.2 strictMono_id h q⟩

theorem p261_l39 (h : Lim (root s) 0) : ∀ x, Conv (terms s x) := by
  apply (remark_7_3_11 s).1.mp
  intro R p; apply p259_l20 p; intro e q
  simpa using limitGrowth h _ (add_pos (by positivity : 0 < 1/R) q)

theorem example_7_3_26 : Rad (fun n => n) 1 ∧
    ∀ x : ℝ, |x| < 1 → SumTo (terms (fun n => n) x) (x/(1-x)^2) := by
  have t : Lim (root (fun n => n)) 1 := by change Lim (fun n : ℕ => |(n:ℝ)|^(1/(n:ℝ))) 1; simpa using proposition_3_2_17
  exact ⟨by simpa using corollary_7_3_25 t one_pos,
    fun _ i => ofSum (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs]))⟩

theorem p262_l07 (p : exp 1 < x) :
    HasDerivAt (fun y => exp (log y/y)) ((1-log x)/x^2*exp (log x/x)) x ∧
    (1-log x)/x^2*exp (log x/x) < 0 := by
  have q := (exp_pos _).trans p
  constructor
  · apply ((Real.hasDerivAt_log q.ne').div (hasDerivAt_id' x) q.ne').exp.congr_deriv
    simp only [Pi.div_apply]; field_simp <;> ring
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr ((lt_log_iff_exp_lt q).mpr p))
    (by positivity)) (exp_pos _)

abbrev exercise_7_3_4 := example_7_3_26

lemma unitRadius (h : Inside s 1) (t : ¬Lim s 0) : Rad s 1 := by
  refine ⟨⟨one_pos,h⟩,fun r j => le_of_not_gt fun l => t ?_⟩
  simpa only [show terms s 1 = s by funext n; simp [terms,term]] using (proposition_3_3_13 (j.2 1 (by simpa using l))).1

lemma unitFailure (t : ¬Lim s 0) (p : 1 ≤ |x|) : ¬Conv (terms s x) := by
  intro k
  apply t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp
    (proposition_3_3_13 k).1)
  intro n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,terms,term,abs_mul,abs_pow]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ p)

theorem exercise_7_3_5 (f : ℝ → ℝ) (k : f = sin ∨ f = cos) :
    Rad (fun n => f n) 1 ∧ ∀ x : ℝ, Conv (terms (fun n => f n) x) ↔ |x| < 1 := by
  have B : ∀ n : ℕ, |f n| ≤ 1 := by rcases k with rfl|rfl; exact fun _ => abs_sin_le_one _; exact fun _ => abs_cos_le_one _
  have h : Inside (fun n => f n) 1 := by
    simpa using (corollary_7_3_9 (a := 1) (s := fun n => f n) (B := 1) (by simpa [terms,term]))
  have w : ¬Lim (fun n => f n) 0 := by
    have q := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
    intro l
    rcases k with rfl|rfl
    · exact q.ne' (p250_l30 (x := 1) (z := 0) (by simpa using l))
    have H := exercise_7_1_23_hint (x := 1) (z := 0) (by simpa using l)
    nlinarith [sin_sq_add_cos_sq 1]
  exact ⟨unitRadius h w,fun x => ⟨fun t => lt_of_not_ge (fun p => unitFailure w p t),h x⟩⟩

theorem exercise_7_3_3_counterexample (x : ℝ) : Conv (terms (fun n => (0 : Polynomial ℝ).eval n) x) :=
  ⟨0,by change Tendsto (fun n => ∑ j ∈ Finset.range n, (0:Polynomial ℝ).eval (j:ℝ)*x^j) atTop (𝓝 0); simp⟩

lemma polyLower (P : Polynomial ℝ) (p : P ≠ 0) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ |P.eval (n:ℝ)| := by
  rcases lt_or_ge 0 P.degree with l|l
  · exact ⟨1,one_pos,((P.abs_tendsto_atTop l).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)⟩
  have h := Polynomial.eq_C_of_degree_le_zero l
  have z : P.coeff 0 ≠ 0 := fun w => p (by rw [h,w,Polynomial.C_0])
  exact ⟨_,abs_pos.mpr z,Eventually.of_forall fun n => by
    rw [show P.eval (n:ℝ) = P.coeff 0 by exact (congrArg (Polynomial.eval (n:ℝ)) h).trans (by simp)]⟩

lemma polyNull (P : Polynomial ℝ) (i : |x| < 1) :
    Lim (terms (fun n => P.eval (n:ℝ)) x) 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => change Lim (fun n : ℕ => (P+Q).eval (n:ℝ)*x^n) 0; simpa [terms,term,add_mul] using h.add k
  | monomial m c =>
    change Lim (fun n : ℕ => (Polynomial.monomial m c).eval (n:ℝ)*x^n) 0
    simpa [terms,term,mul_assoc] using
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one m i).const_mul c

theorem exercise_7_3_3_corrected (P : Polynomial ℝ) (p : P ≠ 0) (x : ℝ) :
    Conv (terms (fun n => P.eval (n:ℝ)) x) ↔ |x| < 1 := by
  obtain ⟨c,q,w⟩ := polyLower P p
  have z : ¬Lim (fun n => P.eval (n:ℝ)) 0 := fun l => q.not_ge (by simpa using ge_of_tendsto l.abs w)
  exact ⟨fun h => lt_of_not_ge fun k => unitFailure z k h,
    (theorem_7_3_8 _ one_pos).1.mp (fun _ => polyNull P) x⟩

theorem exercise_7_3_6_hint (P : Polynomial ℝ) (p : P ≠ 0) :
    Lim (root (fun n => P.eval (n:ℝ))) 1 := by
  obtain ⟨c,q,w⟩ := polyLower P p
  have t : Lim (fun n => c^(1/(n:ℝ))) 1 := by
    simpa using (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl q.ne')
  apply tendsto_order.mpr; constructor
  · intro l j
    filter_upwards [w,t.eventually (lt_mem_nhds j)] with n h i
    exact i.trans_le (rpow_le_rpow q.le h (by positivity))
  intro b i
  obtain ⟨y,l,j⟩ := exists_between i
  have k := p259_l09 one_pos (s := fun n => P.eval (n:ℝ)) (fun _ => polyNull P) _ (sub_pos.mpr l)
  filter_upwards [k,eventually_gt_atTop 0] with n h t
  have Y : 0 < y := by linarith
  rw [div_one,add_sub_cancel] at h
  exact lt_of_le_of_lt (by
    unfold root; rw [one_div]; exact (rpow_le_rpow (abs_nonneg _) h (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
      (pow_rpow_inv_natCast Y.le t.ne')) j

theorem exercise_7_3_6_counterexample (x : ℝ) : Conv (terms (fun _ => 0/1) x) :=
  by simpa using exercise_7_3_3_counterexample x

theorem exercise_7_3_6_corrected (P Q : Polynomial ℝ) (p : P ≠ 0) (q : ∀ n : ℕ, Q.eval (n:ℝ) ≠ 0) :
    Rad (fun n => P.eval (n:ℝ)/Q.eval (n:ℝ)) 1 := by
  have z : Q ≠ 0 := fun h => q 0 (by simp [h])
  have t := (exercise_7_3_6_hint P p).div (exercise_7_3_6_hint Q z) one_ne_zero
  have l : Lim (root (fun n => P.eval (n:ℝ)/Q.eval (n:ℝ))) 1 := by
    rw [show root (fun n : ℕ => P.eval (n:ℝ)/Q.eval (n:ℝ)) = (root (fun n : ℕ => P.eval (n:ℝ)))/(root (fun n : ℕ => Q.eval (n:ℝ))) by funext n; simp [root,abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _)]]
    simpa using t
  simpa using corollary_7_3_25 l one_pos

abbrev Subsequence := @definition_7_3_17
abbrev SquareSubsequence := @example_7_3_18_1
abbrev OddSubsequence := @example_7_3_18_2
abbrev NegativeQuadraticIndex := @example_7_3_18_3_counterexample
abbrev RecoveredQuadratic := @example_7_3_18_3_corrected
abbrev RepeatedFirst := @example_7_3_18_4
abbrev SubsequenceLimit := @remark_7_3_19
abbrev RootCluster := @proposition_7_3_20
abbrev RootRadiusCap := @corollary_7_3_21
abbrev RootLowerRadius := @corollary_7_3_22
abbrev LargestRadius := @definition_7_3_23
abbrev RadiusInterior := @remark_7_3_24_1
abbrev RadiusExterior := @remark_7_3_24_2
abbrev RootRadius := @corollary_7_3_25
abbrev ZeroRootConvention := @p261_l39
abbrev ArithmeticGeometric := @example_7_3_26
abbrev DecreasingRoots := @p262_l07
abbrev WeightedGeometricExercise := @exercise_7_3_4
abbrev TrigRadii := @exercise_7_3_5
abbrev ZeroPolynomialSeries := @exercise_7_3_3_counterexample
abbrev PolynomialRadius := @exercise_7_3_3_corrected
abbrev PolynomialRootHint := @exercise_7_3_6_hint
abbrev ZeroRationalCoefficients := @exercise_7_3_6_counterexample
abbrev RationalCoefficientRadius := @exercise_7_3_6_corrected

end
end Bridger.RealAnalysisConstructive.Chapter07
