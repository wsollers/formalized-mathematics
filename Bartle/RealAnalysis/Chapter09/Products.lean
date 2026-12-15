import Bartle.RealAnalysis.Chapter09.Growth
import Bartle.RealAnalysis.Chapter09.IntegralTest

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real

def failsRatio (x : SeqR) :=
  (¬ ∃ r < (1:ℝ), ∀ᶠ n in atTop, ratio x n ≤ r) ∧ ¬ (∀ᶠ n in atTop, 1 ≤ ratio x n)

theorem ratioObstruction {x : SeqR} (h : ordered x) (u : NZ x)
    (g : ∀ N, ∃ n ≥ N, x n ≠ 0 ∧ |x n| ≤ |x (n+1)|) : failsRatio x := by
  refine ⟨?_,fun e => theorem_9_2_4_b u e h⟩
  rintro ⟨r,p,t⟩
  obtain ⟨N,b⟩ := eventually_atTop.mp t
  obtain ⟨n,l,e,a⟩ := g N
  have z := b n l
  rw [ratio,abs_div,div_le_iff₀ (abs_pos.mpr e)] at z
  nlinarith [abs_pos.mpr e]
def mixed (n : ℕ) : ℝ := if Even n then 1/(n:ℝ)^3 else 1/(n:ℝ)^2
-- 274:37-38 MixedPowerTests
theorem exercise_9_2_5 : ordered mixed ∧ failsRatio mixed ∧ Lim (root mixed) 1 ∧
    (∀ᶠ n in atTop, root mixed n < 1) := by
  have t : ordered mixed := by
    apply theorem_3_7_7_a _ example_3_7_6_c
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold mixed; split
    · exact ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by rw [pow_succ]; nlinarith [sq_nonneg ((n:ℝ)-1)])⟩
    · exact ⟨by positivity,le_rfl⟩
  have u : NZ mixed := by intro n hn; unfold mixed; split <;> positivity
  refine ⟨t,ratioObstruction t u ?_,?_,?_⟩
  · intro N
    let n := 2*(N+2)
    have hn : 4 ≤ n := by unfold n; omega
    have e : Even n := ⟨N+2,by unfold n; omega⟩
    refine ⟨n,by unfold n; omega,u n (by omega),?_⟩
    rw [mixed,mixed,if_pos e,if_neg (by simpa [Nat.even_add_one] using e)]
    push_cast
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have p : (4:ℝ) ≤ n := by exact_mod_cast hn
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (sq_nonneg (n:ℝ))]
  · apply Metric.tendsto_nhds.mpr; intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (example_9_2_7_b 3) ε he,
      Metric.tendsto_nhds.mp (example_9_2_7_b 2) ε he] with n a b
    unfold root mixed; split <;> simp_all [root,pTerm]
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have p : (1:ℝ) < n := by exact_mod_cast hn
    apply rpow_lt_one (abs_nonneg _) _ (by positivity)
    unfold mixed; split <;> rw [abs_of_nonneg (by positivity),one_div] <;>
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ p (by decide))

def flipPower (a : ℝ) (n : ℕ) := a^(if Even n then n-1 else n+1)
-- 274:51-53 SwappedGeometricTests
theorem exercise_9_2_8 {a : ℝ} (p : 0 < a) (q : a < 1) :
    (∀ n ≥ 2, root (flipPower a) n ≤ √a) ∧ √a < 1 ∧ Absolute (flipPower a) ∧
    failsRatio (flipPower a) := by
  have e (n : ℕ) (hn : 2 ≤ n) : root (flipPower a) n ≤ √a := by
    have z : 0 < (n:ℝ) := by positivity
    rw [root,flipPower,abs_of_nonneg (by positivity),← rpow_natCast,
      ← rpow_mul p.le,sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_ge p q.le
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by norm_num) z]
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    split <;> push_cast [Nat.cast_sub (by omega : 1 ≤ n)] <;> linarith
  have l : √a < 1 := by nlinarith [sq_sqrt p.le,sqrt_nonneg a]
  have h := theorem_9_2_2_a l ((eventually_ge_atTop 2).mono e)
  refine ⟨e,l,h,ratioObstruction (theorem_9_1_2 h) (fun _ _ => by unfold flipPower; positivity) ?_⟩
  intro N
  refine ⟨2*N+1,by omega,by unfold flipPower; positivity,?_⟩
  simp [flipPower,Nat.even_add_one,abs_of_pos p,abs_pow]
  exact pow_le_pow_of_le_one p.le q.le (by omega)

def products (r : SeqR) (n : ℕ) := ∏ i ∈ range n, r i
theorem prodNZ {r : SeqR} (p : ∀ i, r i ≠ 0) : NZ (products r) :=
  fun _ _ => prod_ne_zero_iff.mpr fun i _ => p i
theorem prodRatio {r : SeqR} (p : ∀ i, r i ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ratio (products r) n = |r n| := by
  have z := prodNZ p n hn
  rw [ratio,products,prod_range_succ]; change |products r n * _ / products r n| = _
  rw [mul_div_cancel_left₀ _ z]
def oddProduct (n : ℕ) := ∏ i ∈ range n, (2*(i:ℝ)+3)
def evenProduct (n : ℕ) := ∏ i ∈ range n, (2*(i:ℝ)+2)
-- 274:42-47 FactorialOddProduct
theorem exercise_9_2_7_a : Absolute (fun n => n.factorial/oddProduct n) := by
  have p (n) : 0 < oddProduct n := prod_pos fun _ _ => by positivity
  apply theorem_9_2_4_a (fun n _ => (div_pos (by positivity) (p n)).ne')
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ratio,Nat.factorial_succ,show oddProduct (n+1) = oddProduct n*(2*n+3) from prod_range_succ _ _]
  have := p n; push_cast; rw [abs_of_nonneg (by positivity)]; field_simp; linarith
-- 274:46-47 InverseCentralBinomial
theorem exercise_9_2_7_b : Absolute (fun n => (n.factorial:ℝ)^2/(2*n).factorial) := by
  apply theorem_9_2_4_a (fun _ _ => by positivity) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  filter_upwards with n
  rw [ratio,Nat.mul_succ,Nat.factorial_succ,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n)]
  push_cast; rw [abs_of_nonneg (by positivity)]; field_simp; nlinarith

def wallis (k n : ℕ) := evenProduct n/(∏ i ∈ range n, (2*(i:ℝ)+k))
theorem wallisPos (k : ℕ) (hk : 0 < k) (n) : 0 < wallis k n :=
  div_pos (prod_pos fun _ _ => by positivity) (prod_pos fun _ _ => by positivity)
theorem wallisRatio (k : ℕ) (hk : 0 < k) (n : ℕ) :
    ratio (wallis k) n = (2*n+2)/(2*(n:ℝ)+k) := by
  rw [ratio,abs_of_pos (div_pos (wallisPos _ hk _) (wallisPos _ hk _))]
  have e : 0 < ∏ i ∈ range n, (2*(i:ℝ)+k) := prod_pos fun _ _ => by positivity
  have d : 0 < ∏ i ∈ range n, (2*(i:ℝ)+2) := prod_pos fun _ _ => by positivity
  unfold wallis evenProduct; rw [prod_range_succ,prod_range_succ]; field_simp
-- 274:48-49 WallisSeries
theorem exercise_9_2_7_c : divergent (wallis 3) := by
  intro h
  have p := wallisPos 3 (by decide)
  apply theorem_9_2_8_b (fun i _ => (p i).ne') (le_refl 1) _ ((p266_l03 fun i _ => (p i).le).mpr h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR := Nat.cast_le (α := ℝ).mpr hn
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hnR
  rw [wallisRatio _ (by decide)]; norm_num; field_simp; linarith
-- 274:48-49 ShiftedWallisSeries
theorem exercise_9_2_7_d : Absolute (wallis 5) := by
  apply theorem_9_2_8_a (fun i _ => (wallisPos 5 (by decide) i).ne') (by norm_num : (1:ℝ)<5/4)
  filter_upwards [eventually_ge_atTop 13] with n hn
  have hnR := Nat.cast_le (α := ℝ).mpr hn
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hnR
  rw [wallisRatio _ (by decide)]; norm_num; field_simp; linarith

-- 275:8-11 RisingProductCriterion
theorem exercise_9_2_17 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ordered (products (fun i => (p+i+1)/(q+i+1))) ↔ p+1 < q := by
  let r := fun i : ℕ => (p+i+1)/(q+i+1)
  have z (i) : r i ≠ 0 := by unfold r; positivity
  have b (i) : 0 ≤ products r i := prod_nonneg fun _ _ => by unfold r; positivity
  rw [← p266_l03 (fun i _ => b i)]
  constructor
  · intro h; by_contra! e
    apply theorem_9_2_8_b (prodNZ z) (le_refl 1) _ h
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [prodRatio z n hn]; unfold r; rw [abs_of_pos (by positivity)]
    field_simp; nlinarith
  · intro h
    have t : Lim (raabe (products r)) (q-p) := by
      have l := (tendsto_const_nhds (x := q-p)).div
        ((example_3_1_6_a.const_mul (q+1)).const_add 1) (by norm_num)
      norm_num at l
      apply l.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
      rw [raabe,prodRatio z n hn]; unfold r; rw [abs_of_pos (by positivity)]
      simp only [Pi.div_apply]; field_simp <;> ring
    exact (corollary_9_2_9 (prodNZ z) t).1 (by linarith)

def hyperRatio (a b c : ℝ) (i : ℕ) := (a+i)*(b+i)/(((i:ℝ)+1)*(c+i))
abbrev regularParam (a : ℝ) := ∀ i : ℕ, a+(i:ℝ) ≠ 0
variable {a b c : ℝ}
theorem hyperNZ (ha : regularParam a) (hb : regularParam b) (hc : regularParam c) (i) :
    hyperRatio a b c i ≠ 0 :=
  div_ne_zero (mul_ne_zero (ha i) (hb i)) (mul_ne_zero (by positivity) (hc i))
theorem hyperPos (a b c : ℝ) : ∀ᶠ i in atTop, 0 < hyperRatio a b c i := by
  filter_upwards [natTop.eventually (eventually_gt_atTop (-a)),
    natTop.eventually (eventually_gt_atTop (-b)),natTop.eventually (eventually_gt_atTop (-c))]
    with n l m k
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by positivity) (by linarith))
-- 386:49-50 HypergeometricRaabeLimit
theorem hint_9_2_18 (ha : regularParam a) (hb : regularParam b) (hc : regularParam c) :
    Lim (raabe (products (hyperRatio a b c))) (c-a-b+1) := by
  have t := example_3_1_6_a
  have g := ((t.const_mul (c-a*b)).const_add (c-a-b+1)).div
    ((t.const_add 1).mul ((t.const_mul c).const_add 1)) (by norm_num)
  simp only [mul_zero,add_zero,mul_one,div_one] at g
  apply g.congr'; filter_upwards [eventually_ge_atTop 1,hyperPos a b c] with n hn l
  rw [raabe,prodRatio (hyperNZ ha hb hc) n hn,abs_of_pos l,hyperRatio]
  have nz := hc n
  simp only [Pi.div_apply]; field_simp [nz] <;> ring_nf <;> field_simp [nz] <;> ring
-- 275:15-19 HypergeometricSeries
theorem exercise_9_2_18 (ha : regularParam a) (hb : regularParam b) (hc : regularParam c) :
    let x := products (hyperRatio a b c)
    (a+b < c → Absolute x) ∧ (c < a+b → divergent x) := by
  intro x
  have u := hyperNZ ha hb hc
  have l := corollary_9_2_9 (prodNZ u) (hint_9_2_18 ha hb hc)
  refine ⟨fun e => l.1 (by linarith),fun e h => l.2 (by linarith) ?_⟩
  obtain ⟨N,g⟩ := eventually_atTop.mp (hyperPos a b c)
  let d := |x N|/x N
  apply (exercise_3_7_2 _).mpr (scaleSeries d h)
  filter_upwards [eventually_ge_atTop N] with n hn
  induction n,hn using Nat.le_induction with
  | base => exact (div_mul_cancel₀ _ (prod_ne_zero_iff.mpr fun i _ => u i : x N ≠ 0)).symm
  | succ n hn ih =>
    change |x (n+1)| = d*x (n+1)
    rw [show x (n+1) = x n*hyperRatio a b c n from prod_range_succ _ _,abs_mul,
      abs_of_pos (g n hn),ih,mul_assoc]

abbrev MixedPowerTests := @exercise_9_2_5
abbrev SwappedGeometricTests := @exercise_9_2_8
abbrev FactorialOddProduct := @exercise_9_2_7_a
abbrev InverseCentralBinomial := @exercise_9_2_7_b
abbrev WallisSeries := @exercise_9_2_7_c
abbrev ShiftedWallisSeries := @exercise_9_2_7_d
abbrev RisingProductCriterion := @exercise_9_2_17
abbrev HypergeometricRaabeLimit := @hint_9_2_18
abbrev HypergeometricSeries := @exercise_9_2_18

end
end Bartle.RealAnalysis.Chapter09
