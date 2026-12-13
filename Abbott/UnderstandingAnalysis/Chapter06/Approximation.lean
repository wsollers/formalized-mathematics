import Abbott.UnderstandingAnalysis.Chapter06.Roots
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Polynomial.Basic

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open Polynomial
def Near (A : Set ℝ) (F : ℝ → ℝ) (ε : ℝ) (p : ℝ[X]) := ∀ x ∈ A, |p.eval x - F x| < ε
variable {ε : ℝ}

theorem theorem_6_7_1 (h : ContinuousOn F (Icc a b)) (e : 0 < ε) :
    ∃ p, Near (Icc a b) F ε p := exists_polynomial_near_of_continuousOn a b F h ε e
abbrev WeierstrassApproximation := @theorem_6_7_1

theorem exercise_6_7_1 (h : ContinuousOn F (Icc a b)) :
    ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval x) F atTop (Icc a b) := by
  choose p hp using fun n : ℕ => theorem_6_7_1 h (by positivity : 0 < 1/((n:ℝ)+1))
  exact ⟨p,byMajorant tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n y hy => (hp n y hy).le)⟩
abbrev PolynomialSequence := @exercise_6_7_1

theorem exercise_6_7_3_a : EqOn (fun x : ℝ => x^2) abs {-1,0,1} ∧
    ∀ x : ℝ, |x| ≤ 1 → x^2 ≤ |x| := by
  constructor
  · intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> norm_num
  intro y hy
  nlinarith [abs_nonneg y,sq_abs y]
abbrev QuadraticInterpolation := @exercise_6_7_3_a

theorem exercise_6_7_3_b : EqOn (fun x : ℝ => (7*x^2-4*x^4)/3) abs {-1,-1/2,0,1/2,1} ∧
    ∀ x : ℝ, (7*x^2-4*x^4)/3-|x| = |x| * (1-|x|)*(2*|x|-1)*(2*|x|+3)/3 := by
  constructor
  · intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num
  intro y; rw [← sq_abs y,show y^4 = |y|^4 by rw [Even.pow_abs (by exact ⟨2,rfl⟩ : Even 4)]]; ring
abbrev QuarticInterpolation := @exercise_6_7_3_b

theorem exercise_6_7_7_a (e : 0 < ε) : ∃ p, Near (Icc (-1) 1) abs ε p := by
  have u := theorem_6_5_2 (u := rootC) (a := 1) (by simpa using exercise_6_7_6_b)
  rw [abs_one] at u
  obtain ⟨n,hn⟩ := (definition_6_4_1.mp u) ε e
  let p : ℝ[X] := ∑ i ∈ Finset.range n, C (rootC i)*X^i
  have h : Near (Icc 0 1) (fun t => Real.sqrt (1-t)) ε p := by
    intro z hz
    have k : |z| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
    have t := hn n le_rfl z (abs_le.mp k)
    rw [(exercise_6_7_6_c k).tsum_eq] at t
    simpa [p,eval_finsetSum,powers] using t
  refine ⟨p.comp (1-X^2),fun y hy => ?_⟩
  have t := h (1-y^2) ⟨by nlinarith [hy.1,hy.2],by nlinarith [sq_nonneg y]⟩
  simpa [eval_comp,Real.sqrt_sq_eq_abs] using t
abbrev AbsoluteViaRoot := @exercise_6_7_7_a

theorem exercise_6_7_7_b (a b : ℝ) (e : 0 < ε) : ∃ p, Near (Icc a b) abs ε p :=
  by
    let M := |a|+|b|+1
    have m : 0 < M := by unfold M; positivity
    obtain ⟨p,h⟩ := exercise_6_7_7_a (div_pos e m)
    refine ⟨C M * p.comp (X * C M⁻¹),fun y hy => ?_⟩
    have k : |y/M| ≤ 1 := by
      rw [abs_div,abs_of_pos m,div_le_one m]
      unfold M
      exact abs_le.mpr ⟨by linarith [hy.1,neg_le_abs a,abs_nonneg b],
        by linarith [hy.2,le_abs_self b,abs_nonneg a]⟩
    have t := (lt_div_iff₀ m).mp (h _ (abs_le.mp k))
    rw [← abs_of_pos m,← abs_mul,abs_of_pos m,sub_mul,abs_div,abs_of_pos m,div_mul_cancel₀ _ m.ne'] at t
    rw [eval_mul,eval_C,eval_comp,eval_mul,eval_X,eval_C,← div_eq_mul_inv,mul_comm M]; exact t
abbrev AbsoluteOnIntervals := @exercise_6_7_7_b

theorem exercise_6_7_9_a : ContinuousOn (fun y : ℝ => 1/y) (Ioo 0 1) ∧
    ¬ ∃ p, Near (Ioo 0 1) (fun y => 1/y) 1 p := by
  refine ⟨continuousOn_const.div continuousOn_id (fun y h => h.1.ne'),?_⟩
  rintro ⟨p,h⟩
  have t : Tendsto (fun y : ℝ => 1/y) (𝓝[>] 0) atTop := by simpa using tendsto_inv_nhdsGT_zero
  obtain ⟨y,hy,hp,hq⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (((p.continuous.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds (lt_add_one (p.eval 0)))).and
      (t.eventually (eventually_gt_atTop (p.eval 0+2))))).exists
  linarith [(abs_lt.mp (h y hy)).1]
abbrev OpenIntervalFailure := @exercise_6_7_9_a

theorem exercise_6_7_9_b : ContinuousOn Real.sin (Ici 0) ∧ ¬ ∃ p, Near (Ici 0) Real.sin 1 p := by
  refine ⟨Real.continuous_sin.continuousOn,?_⟩
  rintro ⟨p,h⟩
  by_cases d : 0 < p.degree
  · obtain ⟨y,hy,k⟩ := ((eventually_ge_atTop 0).and ((p.abs_tendsto_atTop d).eventually
      (eventually_gt_atTop 2))).exists
    have t := abs_lt.mp (h y hy)
    exact k.not_ge (abs_le.mpr ⟨by linarith [Real.neg_one_le_sin y],by linarith [Real.sin_le_one y]⟩)
  rw [eq_C_of_degree_le_zero (le_of_not_gt d)] at h
  have s := h (Real.pi/2) (show 0 ≤ Real.pi/2 by positivity)
  have t := h (Real.pi+Real.pi/2) (show 0 ≤ Real.pi+Real.pi/2 by positivity)
  simp [Real.sin_add,abs_lt] at s t
  linarith
abbrev ClosedRayFailure := @exercise_6_7_9_b

theorem polynomialPrimitive (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u+v,map_add _ _ _⟩
  | monomial n a =>
    exact ⟨monomial (n+1) (a/(n+1:ℝ)),by rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]⟩

theorem exercise_6_7_11 (h : ∀ y ∈ Icc a b, HasDerivWithinAt F (G y) (Icc a b) y)
    (g : ContinuousOn G (Icc a b)) (e : 0 < ε) :
    ∃ p, Near (Icc a b) F ε p ∧ Near (Icc a b) G ε (derivative p) := by
  let δ := ε/(|b-a|+1)
  have d : 0 < δ := by unfold δ; positivity
  have k : δ*(|b-a|+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp⟩ := theorem_6_7_1 g d
  obtain ⟨q,rfl⟩ := polynomialPrimitive p
  let w := q + C (F a-q.eval a)
  have r : derivative w = derivative q := by simp [w]
  refine ⟨w,?_,by rw [r]; exact fun y hy => (hp y hy).trans_le (by nlinarith [abs_nonneg (b-a)])⟩
  intro y hy
  have s := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z hz => (w.hasDerivAt z).hasDerivWithinAt.sub (h z hz))
    (fun z hz => by rw [Real.norm_eq_abs,r]; exact (hp z (Ico_subset_Icc_self hz)).le) y hy
  have l : w.eval a = F a := by simp [w]
  simp only [Pi.sub_apply,l,sub_self,sub_zero,Real.norm_eq_abs] at s
  exact s.trans_lt (by nlinarith [hy.2,le_abs_self (b-a)])
abbrev SimultaneousApproximation := @exercise_6_7_11

theorem theorem_P222L005 {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (B : Subalgebra ℝ C(Y,ℝ)) (h : B.SeparatesPoints) :
    B.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints B h
abbrev StoneWeierstrass := @theorem_P222L005

end Abbott.UnderstandingAnalysis.Chapter06
