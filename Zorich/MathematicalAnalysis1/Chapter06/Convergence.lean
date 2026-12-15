import Zorich.MathematicalAnalysis1.Chapter06.PowerTails
import Zorich.MathematicalAnalysis1.Chapter03.Tests
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b c x y I J : ℝ} {ω : EndPoint} {f g : ℝ → ℝ}

def SmallTails (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) :=
  ∀ ε > 0, ∃ B ∈ part a ω, ∀ x ∈ part a ω, ∀ y ∈ part a ω,
    B < x → B < y → |∫ t in x..y, f t| < ε

-- 418:15-38 proposition IntegralCauchy | Both upper limits are arbitrary beyond the same strict threshold; their order is immaterial.
theorem proposition_6_5_2 (h : Local f a ω) : Converges f a ω ↔ SmallTails f a ω := by
  have R : Converges f a ω ↔ Cauchy (map (p380_l77 f a) ω.near) := by
    rw [cauchy_map_iff_exists_tendsto]
    exact ⟨fun ⟨I,k⟩ => ⟨I,k.2⟩,fun ⟨I,k⟩ => ⟨I,h,k⟩⟩
  rw [R,Metric.cauchy_iff]
  constructor
  · rintro ⟨_,H⟩ ε l
    obtain ⟨S,U,D⟩ := H ε l
    obtain ⟨B,m,v⟩ := threshold h.1 (show ∀ᶠ t in ω.near, p380_l77 f a t ∈ S from U)
    refine ⟨B,m,fun x hx y hy u w => ?_⟩
    rw [h.increment hx hy,← Real.dist_eq]
    exact D _ (v y hy.2 w) _ (v x hx.2 u)
  intro k
  refine ⟨inferInstance,fun ε l => ?_⟩
  obtain ⟨B,m,v⟩ := k ε l
  refine ⟨p380_l77 f a '' {t | B < t ∧ t ∈ ω.below},
    mem_map.mpr (mem_of_superset (later m.2) (fun t ht => mem_image_of_mem _ ht)),?_⟩
  rintro _ ⟨x,⟨l,p⟩,rfl⟩ _ ⟨y,⟨r,q⟩,rfl⟩
  have u : x ∈ part a ω := ⟨m.1.trans l.le,p⟩
  have w : y ∈ part a ω := ⟨m.1.trans r.le,q⟩
  rw [Real.dist_eq,← h.increment w u]; exact v y w x u r l

-- 418:41-45 definition AbsoluteIntegral | Retain local proper integrability of the original signed function.
def definition_6_5_4 (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) :=
  Local f a ω ∧ Converges (fun t => |f t|) a ω

-- 418:46-58 claim AbsoluteImpliesConvergent | Compare tail moduli in both orientations.
theorem p418_l46 (h : definition_6_5_4 f a ω) : Converges f a ω := by
  obtain ⟨H,I,k⟩ := h
  apply (proposition_6_5_2 H).mpr
  intro ε l
  obtain ⟨B,m,v⟩ := (proposition_6_5_2 k.1).mp ⟨I,k⟩ ε l
  refine ⟨B,m,fun x hx y hy s t => ?_⟩
  rcases le_total x y with u|u
  · exact (abs_integral_le_integral_abs u).trans_lt
      ((le_abs_self _).trans_lt (v x hx y hy s t))
  rw [integral_symm,abs_neg]
  exact (abs_integral_le_integral_abs u).trans_lt ((le_abs_self _).trans_lt (v y hy x hx t s))

lemma cumulative_mono (h : Local f a ω) (p : ∀ x ∈ part a ω, 0 ≤ f x) :
    MonotoneOn (p380_l77 f a) (part a ω) := by
  intro x hx y hy k
  rw [← sub_nonneg,← h.increment hx hy]
  exact integral_nonneg k fun t ht => p _ (portion hx hy (by rwa [uIcc_of_le k]))

lemma truncation_le (h : HasTail f a ω I) (p : ∀ x ∈ part a ω, 0 ≤ f x) (m : x ∈ part a ω) :
    p380_l77 f a x ≤ I :=
  ge_of_tendsto h.2 ((later m.2).mono fun _ u => cumulative_mono h.1 p m ⟨m.1.trans u.1.le,u.2⟩ u.1.le)

-- 419:4-8 proposition BoundedPrimitives | Nonnegative truncations make a single upper bound equivalent to boundedness; the supremum is the limit.
theorem proposition_6_5_3 (h : Local f a ω) (p : ∀ x ∈ part a ω, 0 ≤ f x) :
    Converges f a ω ↔ BddAbove (p380_l77 f a '' part a ω) := by
  constructor
  · rintro ⟨I,u⟩; exact ⟨I,by rintro _ ⟨x,m,rfl⟩; exact truncation_le u p m⟩
  intro B
  have M : a ∈ part a ω := ⟨show a ≤ a from le_rfl,h.1⟩
  refine ⟨sSup (p380_l77 f a '' part a ω),h,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨_,⟨x,hx,rfl⟩,k⟩ := exists_lt_of_lt_csSup ((Set.nonempty_of_mem M).image _) hb
    filter_upwards [later hx.2] with y u
    exact k.trans_le (cumulative_mono h p hx ⟨hx.1.trans u.1.le,u.2⟩ u.1.le)
  intro b hb
  filter_upwards [later h.1] with y u
  exact (le_csSup B (mem_image_of_mem _ (show y ∈ part a ω from ⟨u.1.le,u.2⟩))).trans_lt hb

-- 419:23-47 estimate UnitCellTest | Sum the two endpoint rectangles over all k successive unit cells.
theorem p419_l23 (h : Local f 1 .infinity) (u : AntitoneOn f (Ici 1)) (k : ℕ) :
    (∑ i ∈ Finset.range k, f (↑i+2)) ≤ p380_l77 f 1 (↑k+1) ∧
    p380_l77 f 1 (↑k+1) ≤ ∑ i ∈ Finset.range k, f (↑i+1) := by
  induction k with
  | zero => simp [p380_l77]
  | succ k ih =>
    have z : (1:ℝ) ≤ ↑k+1 := by simp
    have a : (↑k+1:ℝ) ∈ part 1 .infinity := ⟨z,trivial⟩
    have b : (↑k+2:ℝ) ∈ part 1 .infinity := ⟨show (1:ℝ) ≤ ↑k+2 by linarith,trivial⟩
    have l : (↑k+1:ℝ) < ↑k+2 := by linarith
    have t := h.segment a b l
    have B := corollary_6_2_1 (f := f) (m := f (↑k+2)) (M := f (↑k+1)) l.le
      (Or.inr (by simpa [l.le] using t)) (fun x hx =>
        ⟨u (z.trans hx.1) (z.trans l.le) hx.2,u z (z.trans hx.1) hx.1⟩)
    rw [h.increment a b,show (↑k+2:ℝ)-(↑k+1) = 1 by ring,mul_one,mul_one] at B
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ,
      show (↑k+1:ℝ)+1 = ↑k+2 by ring]
    constructor <;> linarith [B.1,B.2,ih.1,ih.2]

-- 419:11-47 corollary IntegralSeriesTest | The series begins with f(1), and convergence refers to finite sums, not an assigned divergent sum.
theorem corollary_6_5_1 (h : Local f 1 .infinity) (u : AntitoneOn f (Ici 1))
    (n : ∀ x ∈ Ici (1:ℝ), 0 ≤ f x) :
    Summable (fun k : ℕ => f (↑k+1)) ↔ Converges f 1 .infinity := by
  have p : ∀ x ∈ part 1 .infinity, 0 ≤ f x := fun x hx => n x hx.1
  rw [proposition_6_5_3 h p]
  constructor
  · intro S
    refine ⟨∑' k : ℕ, f (↑k+1),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,l⟩ := exists_nat_gt x
    exact (cumulative_mono h p hx ⟨by simp,trivial⟩ (show x ≤ ↑k+1 by linarith)).trans
      ((p419_l23 h u k).2.trans (S.sum_le_tsum _ fun i _ => n _ (by simp)))
  rintro ⟨C,B⟩
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (c := C)
  · intro i; apply n; simp <;> positivity
  intro k
  norm_num [Nat.cast_add,add_assoc]
  simpa using (p419_l23 h u k).1.trans
    (B (mem_image_of_mem _ (show (↑k+1:ℝ) ∈ part 1 .infinity from ⟨by simp,trivial⟩)))

-- 419:49-56 claim SeriesPowerLink | Same parameter threshold as the earlier series criterion.
theorem p419_l49 (p : ℝ) : Chapter03.conv (fun n => 1/(Chapter03.rank n)^p) ↔
    Converges (reciprocalPower p) 1 .infinity := by
  rw [Chapter03.corollary_3_1_p]
  exact ⟨fun h => ⟨_,example_6_5_1.mpr ⟨h,rfl⟩⟩,fun ⟨_,H⟩ => (example_6_5_1.mp H).1⟩

-- 420:4-28 theorem TailComparison | Compare values as well as convergence; contrapositive transfers divergence upward.
theorem theorem_6_5_1 (h : Local f a ω) (k : HasTail g a ω J)
    (p : ∀ x ∈ part a ω, 0 ≤ f x ∧ f x ≤ g x) : ∃ I, HasTail f a ω I ∧ I ≤ J := by
  have M : a ∈ part a ω := ⟨show a ≤ a from le_rfl,h.1⟩
  have L (x) (hx : x ∈ part a ω) : p380_l77 f a x ≤ p380_l77 g a x :=
    integral_mono_on hx.1 (h.ordinary M hx) (k.1.ordinary M hx) fun t ht =>
      (p _ (portion M hx (by rwa [uIcc_of_le hx.1]))).2
  have C := (proposition_6_5_3 h (fun x hx => (p x hx).1)).mpr
    (show BddAbove _ from ⟨J,by
      rintro _ ⟨x,hx,rfl⟩
      exact (L x hx).trans (truncation_le k (fun t ht => (p t ht).1.trans (p t ht).2) hx)⟩)
  obtain ⟨I,H⟩ := C
  exact ⟨I,H,le_of_tendsto_of_tendsto H.2 k.2 ((later h.1).mono fun t ht => L t ⟨ht.1.le,ht.2⟩)⟩

lemma compare_const (h : Local f a ω) (k : Converges g a ω) (C : ℝ)
    (p : ∀ x ∈ part a ω, 0 ≤ f x ∧ f x ≤ C*g x) : Converges f a ω := by
  obtain ⟨J,H⟩ := k
  have U : HasTail (C • g) a ω (C*J) := by simpa using proposition_6_5_1_b H H C 0
  obtain ⟨I,K,_⟩ := theorem_6_5_1 h U p
  exact ⟨I,K⟩

-- 420:30-36 remark ComparableTails | Eventual two-sided comparison after discarding any initial piece.
theorem p420_l30 (h : Local f a ω) (k : Local g a ω) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (p : ∀ᶠ x in ω.near, 0 ≤ f x ∧ u*f x ≤ g x ∧ g x ≤ v*f x) :
    Converges f a ω ↔ Converges g a ω := by
  obtain ⟨B,m,L⟩ := threshold h.1 p
  obtain ⟨c,l,r⟩ := (later m.2).exists
  have U : c ∈ part a ω := ⟨m.1.trans l.le,r⟩
  rw [p417_l56 h U,p417_l56 k U]
  constructor
  · intro K; apply compare_const (k.cut U) K v; intro t ht
    obtain ⟨n,d,e⟩ := L t ht.2 (l.trans_le ht.1)
    exact ⟨(mul_nonneg hu.le n).trans d,e⟩
  intro H; apply compare_const (h.cut U) H u⁻¹; intro t ht
  obtain ⟨n,d,_⟩ := L t ht.2 (l.trans_le ht.1)
  exact ⟨n,(le_inv_mul_iff₀ hu).mpr d⟩

-- 422:67-68 definition ConditionalIntegral | Convergence, but not absolute convergence.
def definition_6_5_5 (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) :=
  Converges f a ω ∧ ¬ definition_6_5_4 f a ω
abbrev IntegralCauchy := @proposition_6_5_2
abbrev AbsoluteIntegral := @definition_6_5_4
abbrev AbsoluteImpliesConvergent := @p418_l46
abbrev BoundedPrimitives := @proposition_6_5_3
abbrev UnitCellTest := @p419_l23
abbrev IntegralSeriesTest := @corollary_6_5_1
abbrev SeriesPowerLink := @p419_l49
abbrev TailComparison := @theorem_6_5_1
abbrev ComparableTails := @p420_l30
abbrev ConditionalIntegral := @definition_6_5_5
end
end Zorich.MathematicalAnalysis1.Chapter06
