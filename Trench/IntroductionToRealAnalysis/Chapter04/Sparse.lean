import Trench.IntroductionToRealAnalysis.Chapter04.BoundaryValues
import Trench.IntroductionToRealAnalysis.Chapter04.Binomial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology
variable {u : ℕ → ℝ} {a x R : ℝ}

def padded (k : ℕ) (u : ℕ → ℝ) := Function.extend (fun n => k*n) u (0 : ℕ → ℝ)

lemma paddedIdentity {k : ℕ} (p : 0 < k) (u : ℕ → ℝ) (x : ℝ) (a : ℝ) :
    OrderedSum (Power u (x^k)) a ↔ OrderedSum (Power (padded k u) x) a := by
  have d : StrictMono (fun n => k*n) := fun _ _ e => Nat.mul_lt_mul_of_pos_left e p
  apply exercise_4_3_3_b d
  · intro n
    simp only [Power,p106_l65,padded,d.injective.extend_apply,pow_mul]
  intro j hj
  rw [Power,p106_l65,padded,Function.extend_apply' _ _ j hj]; simp

lemma paddedInside {k : ℕ} (p : 0 < k) (h : inside u R) {r : ℝ} (q : r^k ≤ R) :
    inside (padded k u) r := by
  intro z hz
  have w : |z^k| < R := by
    rw [abs_pow]
    exact (pow_lt_pow_left₀ hz (abs_nonneg _) p.ne').trans_le q
  have d : Function.Injective (fun n => k*n) := mul_right_injective₀ p.ne'
  apply absoluteBridge.mpr
  rw [← d.summable_iff (by
    intro i hi
    rw [Power,p106_l65,padded,Function.extend_apply' _ _ i hi]; simp)]
  simpa only [Function.comp_def,Power,p106_l65,padded,d.extend_apply,pow_mul]
    using! absoluteBridge.mp (h _ w)

lemma centeredJet {f : ℝ → ℝ} (h : inside u R) (p : 0 < R)
    (e : ∀ x, |x| < R → OrderedSum (Power u x) (f x)) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial:ℝ)*u n := by
  have k : f =ᶠ[𝓝 0] value u 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr p) p] with x hx
    have t := (p240_l142 h (show |x-0| < R by simpa using abs_lt.mpr hx)).2
    rw [sub_zero] at t
    exact theorem_4_3_2 (e x (abs_lt.mpr hx)) t
  exact (k.iteratedDeriv_eq n).trans (corollary_4_5_6 h p _ n)

-- @287:64-80 VanishingAndRescaledDerivativesAfterMonomialSubstitution
theorem exercise_4_5_13 (h : inside u R) (p : 0 < R) {k : ℕ} (q : 0 < k) :
    let g := fun x => value u 0 (x^k)
    (∀ r, ¬ k ∣ r → iteratedDeriv r g 0 = 0) ∧
    ∀ n, iteratedDeriv (k*n) g 0 =
      ((k*n).factorial:ℝ)/n.factorial * iteratedDeriv n (value u 0) 0 := by
  intro g
  let r := min R 1
  have v : 0 < r := lt_min p one_pos
  have w : r^k ≤ R := (pow_le_of_le_one v.le (min_le_right _ _) q.ne').trans (min_le_left _ _)
  have j := paddedInside q h w
  have e (x : ℝ) (hx : |x| < r) : OrderedSum (Power (padded k u) x) (g x) := by
    apply (paddedIdentity q u x _).mp
    have z : |x^k-0| < R := by
      rw [sub_zero,abs_pow]; exact (pow_lt_pow_left₀ hx (abs_nonneg _) q.ne').trans_le w
    simpa [g] using (p240_l142 h z).2
  constructor
  · intro i hi
    rw [centeredJet j v e,padded,Function.extend_apply' _ _ i
      (fun ⟨n,t⟩ => hi ⟨n,t.symm⟩)]
    simp
  intro n
  have d : Function.Injective (fun m => k*m) := mul_right_injective₀ q.ne'
  rw [centeredJet j v e,padded,d.extend_apply,corollary_4_5_6 h p]; field_simp

lemma evenGeometric : inside (padded 2 (fun n => (-1:ℝ)^n)) 1 := by
  apply paddedInside (R := 1) (by decide) _ (by simp)
  intro z hz
  unfold Power p106_l65; simpa [← mul_pow] using! absoluteBridge.mpr
    (summable_geometric_of_abs_lt_one (r := -z) (by rwa [abs_neg]))

lemma atanDerivativeSeries (y : ℝ) (p : |y| < 1) :
    HasDerivAt arctan (value (padded 2 (fun n => (-1:ℝ)^n)) 0 y) y := by
  have t := (p240_l142 evenGeometric (show |y-0| < 1 by simpa using p)).2
  rw [sub_zero,← paddedIdentity (by decide : 0 < 2)] at t
  have d := (example_4_3_1 (-y^2)).2 (by rw [abs_neg,abs_pow]; nlinarith [abs_nonneg y])
  have e := theorem_4_3_2 t (by unfold Power p106_l65; simpa [← mul_pow] using! d :
    OrderedSum (Power (fun n => (-1:ℝ)^n) (y^2)) (1/(1- -y^2)))
  rw [e,sub_neg_eq_add]
  simpa [one_div] using hasDerivAt_arctan y

-- @288:3-14 GeometricAntiderivativeAndArctangentJet
theorem exercise_4_5_17 :
    (∀ x : ℝ, |x| < 1 →
      OrderedSum (fun n => (-1:ℝ)^n*x^(2*n+1)/idx (2*n)) (arctan x)) ∧
    (∀ n, iteratedDeriv (2*n) arctan 0 = 0 ∧
      iteratedDeriv (2*n+1) arctan 0 = (-1:ℝ)^n*(2*n).factorial) ∧
    OrderedSum (fun n => (-1:ℝ)^n*(√3)⁻¹^(2*n+1)/↑(2*n+1)) (π/6) := by
  let v := padded 2 (fun n => (-1:ℝ)^n)
  have m : StrictMono (fun n : ℕ => 2*n) := fun _ _ e => by dsimp; omega
  have e (x : ℝ) (p : |x| < 1) :
      OrderedSum (fun k => v k/idx k*x^(k+1)) (arctan x) := by
    have t := exercise_4_5_18 (f := arctan) evenGeometric (show |x-0| < 1 by simpa using p)
      (fun y hy => atanDerivativeSeries y (by simpa [abs_lt] using hy))
    simpa [v] using t
  have d (x : ℝ) (p : |x| < 1) : OrderedSum (Power (ic v) x) (arctan x) := by
    have t : OrderedSum (Tail (Power (ic v) x) 1) (arctan x) := e x p
    simpa [prefixSum,Power,p106_l65,ic] using (p089_l24 1).mp t
  have c := centeredJet (icInside evenGeometric) one_pos d
  refine ⟨fun x p => ?_,fun n => ⟨?_,?_⟩,(p288_l03 (x := 0) (by norm_num)).2⟩
  · refine (exercise_4_3_3_b m ?_ ?_ _).mpr (e x p)
    · intro n; simp [v,padded,m.injective.extend_apply,div_mul_eq_mul_div]
    intro i hi
    rw [show v i = 0 by unfold v padded; rw [Function.extend_apply' _ _ i hi]; rfl]; simp
  · rw [c]
    cases n with
    | zero => simp [ic]
    | succ n =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,ic,
        show padded 2 (fun n => (-1:ℝ)^n) (2*n+1) = 0 by
          unfold padded; rw [Function.extend_apply' _ _ _ (by rintro ⟨k,z⟩; omega)]; rfl]
      simp
  erw [c,ic,show padded 2 (fun n => (-1:ℝ)^n) (2*n) = (-1:ℝ)^n from m.injective.extend_apply _ _ n,
    idx,Nat.factorial_succ]
  push_cast; field_simp

-- @566:93-98 ArctangentThirdDerivativeRefutesConstantSign
theorem answer_4_5_17_counterexample : iteratedDeriv 3 arctan 0 ≠ (-1:ℝ)^2*(2:ℕ).factorial := by
  have t := (exercise_4_5_17.2.1 1).2
  norm_num [Nat.factorial] at t ⊢; linarith

def expands (a R : ℝ) (f : ℝ → ℝ) :=
  ∃ u, inside u R ∧ EqOn f (value u a) (Ioo (a-R) (a+R))

lemma primitiveExpansion {f : ℝ → ℝ} (h : inside u R)
    (t : ∀ x ∈ Ioo (a-R) (a+R), HasDerivAt f (value u a x) x) :
    expands a R f := by
  let w := fun n => if n = 0 then f a else ic u n
  have v : inside w R := by
    intro z hz
    apply absoluteBridge.mpr
    refine (absoluteBridge.mp (icInside h z hz)).congr_atTop ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Power,p106_l65,w,hn.ne']
  refine ⟨w,v,fun x hx => ?_⟩
  have p : |x-a| < R := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have d := exercise_4_5_18 h p t
  have e : OrderedSum (Tail (Power w (x-a)) 1) (f x-f a) := by
    exact d
  have k := (p089_l24 1).mp e
  rw [show prefixSum (Power w (x-a)) 1 = f a by simp [w,prefixSum,Power,p106_l65],
    add_sub_cancel] at k
  exact theorem_4_3_2 k (p240_l142 v p).2

-- @288:32-34 DescendAndDifferentiatePowerRepresentations
theorem exercise_4_5_19 {f : ℝ → ℝ} (n : ℕ) (p : 0 < R)
    (d : ∀ k < n, ∀ x ∈ Ioo (a-R) (a+R), DifferentiableAt ℝ (iteratedDeriv k f) x)
    (e : expands a R (iteratedDeriv n f)) : ∀ k, expands a R (iteratedDeriv k f) := by
  let I := Ioo (a-R) (a+R)
  have lower (m : ℕ) (h : m ≤ n) (t : expands a R (iteratedDeriv m f)) : expands a R f := by
    induction m with
    | zero => simpa using t
    | succ m ih =>
      obtain ⟨v,q,w⟩ := t
      apply ih (by omega)
      apply primitiveExpansion q
      intro x hx
      rw [← w hx,iteratedDeriv_succ]
      exact (d m h x hx).hasDerivAt
  obtain ⟨v,q,w⟩ := lower n le_rfl e
  intro k
  refine ⟨dc^[k] v,(p240_l144 q a k).1,fun x hx => ?_⟩
  have z : f =ᶠ[𝓝 x] value v a := (isOpen_Ioo.eventually_mem hx).mono fun y hy => w hy
  exact (z.iteratedDeriv_eq k).trans ((p241_l69 q a k).1 hx)

abbrev VanishingAndRescaledDerivativesAfterMonomialSubstitution := @exercise_4_5_13 -- 287:64-80
abbrev GeometricAntiderivativeAndArctangentJet := @exercise_4_5_17 -- 288:3-14
abbrev ArctangentThirdDerivativeRefutesConstantSign := @answer_4_5_17_counterexample -- 566:93-98
abbrev DescendAndDifferentiatePowerRepresentations := @exercise_4_5_19 -- 288:32-34

end Trench.IntroductionToRealAnalysis.Chapter04
