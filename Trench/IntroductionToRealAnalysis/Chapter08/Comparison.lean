import Trench.IntroductionToRealAnalysis.Chapter08.Completeness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
variable {X : Type*} {d e : X → X → ℝ}

def definition_8_1_20 (d e : X → X → ℝ) :=
  ∃ a > 0, ∃ b > 0, ∀ x y, a * e x y ≤ d x y ∧ d x y ≤ b * e x y
abbrev Comparable := @definition_8_1_20

theorem p540_l42 (hd : MetricLaws d) (he : MetricLaws e) :
    Comparable d e ↔ ∃ a > 0, ∃ b > 0, ∀ x y, x ≠ y → a ≤ d x y/e x y ∧ d x y/e x y ≤ b := by
  have pos (x y : X) (h : x ≠ y) : 0 < e x y :=
    lt_of_le_of_ne (he.2.1 x y) (Ne.symm (mt (he.2.2.1 x y).1 h))
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨a,ha,b,hb,fun x y k => ⟨(le_div_iff₀ (pos x y k)).mpr (h x y).1,
      (div_le_iff₀ (pos x y k)).mpr (h x y).2⟩⟩
  rintro ⟨a,ha,b,hb,h⟩
  refine ⟨a,ha,b,hb,fun x y => ?_⟩
  by_cases k : x = y
  · simp [(hd.2.2.1 x y).2 k,(he.2.2.1 x y).2 k]
  exact ⟨(le_div_iff₀ (pos x y k)).mp (h x y k).1,(div_le_iff₀ (pos x y k)).mp (h x y k).2⟩
abbrev RatioCharacterization := @p540_l42

theorem theorem_8_1_21 (h : Comparable d e) (s : Set X) : OpenFor d s ↔ OpenFor e s := by
  obtain ⟨a,ha,b,hb,k⟩ := h
  constructor
  · intro f x hx
    obtain ⟨r,hr,t⟩ := f x hx
    exact ⟨r/b,div_pos hr hb,fun y hy => t y ((k y x).2.trans_lt
      (by simpa [mul_comm] using (lt_div_iff₀ hb).mp hy))⟩
  intro f x hx
  obtain ⟨r,hr,t⟩ := f x hx
  exact ⟨a*r,mul_pos ha hr,fun y hy => t y (lt_of_mul_lt_mul_left
    ((k y x).1.trans_lt hy) ha.le)⟩
abbrev EquivalentOpenSets := @theorem_8_1_21

theorem p540_l54_counterexample : ∀ c > (0:ℝ), dist c 0 ≤ c ∧ c ∉ ball (0:ℝ) c := by
  intro c hc
  simp [Real.dist_eq,abs_of_pos hc]
abbrev ClosedRadiusCannotEnsureMembership := p540_l54_counterexample

def Goes (d : X → X → ℝ) (u : ℕ → X) (x : X) :=
  Tendsto (fun n => d (u n) x) atTop (𝓝 0)
def CauchyFor (d : X → X → ℝ) (u : ℕ → X) :=
  Tendsto (fun n : ℕ × ℕ => d (u n.1) (u n.2)) atTop (𝓝 0)
def CompleteFor (d : X → X → ℝ) :=
  ∀ u : ℕ → X, CauchyFor d u → ∃ x, Goes d u x

lemma compareZero {I : Type*} {l : Filter I} (hd : MetricLaws d) (he : MetricLaws e)
    (h : Comparable d e) (x y : I → X) :
    Tendsto (fun i => d (x i) (y i)) l (𝓝 0) ↔ Tendsto (fun i => e (x i) (y i)) l (𝓝 0) := by
  obtain ⟨a,ha,b,hb,k⟩ := h
  constructor
  · intro u
    have q := u.div_const a
    rw [zero_div] at q
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
      (fun _ => he.2.1 _ _) (fun i => (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (k _ _).1))
  intro u
  have q := u.const_mul b
  rw [mul_zero] at q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
    (fun _ => hd.2.1 _ _) (fun _ => (k _ _).2)

theorem theorem_8_1_23_a (hd : MetricLaws d) (he : MetricLaws e) (h : Comparable d e)
    (u : ℕ → X) (x : X) : Goes d u x ↔ Goes e u x :=
  compareZero hd he h u (fun _ => x)
abbrev EquivalentSequenceLimits := @theorem_8_1_23_a
theorem theorem_8_1_23_b (hd : MetricLaws d) (he : MetricLaws e) (h : Comparable d e)
    (u : ℕ → X) : CauchyFor d u ↔ CauchyFor e u :=
  compareZero hd he h (fun n : ℕ × ℕ => u n.1) (fun n => u n.2)
abbrev EquivalentCauchyTests := @theorem_8_1_23_b
theorem theorem_8_1_23_c (hd : MetricLaws d) (he : MetricLaws e) (h : Comparable d e) :
    CompleteFor d ↔ CompleteFor e := by
  simp only [CompleteFor,theorem_8_1_23_a hd he h,theorem_8_1_23_b hd he h]
abbrev EquivalentCompleteness := @theorem_8_1_23_c

section Finite
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {N M : E n → ℝ}

theorem p541_l18 (h : NormLaws N) (x : E n) :
    N x ≤ ‖x‖ * Real.sqrt (∑ i, N (EuclideanSpace.basisFun (Fin n) ℝ i)^2) := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  have k (s : Finset (Fin n)) : N (∑ i ∈ s, B.repr x i • B i) ≤
      ∑ i ∈ s, |B.repr x i| * N (B i) := by
    induction s using Finset.induction_on with
    | empty => simp [(h.2.1 0).2 rfl]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (h.2.2.2 _ _).trans (add_le_add (h.2.2.1 _ _).le ih)
  have u := k Finset.univ
  rw [B.sum_repr] at u
  refine u.trans ?_
  have r := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |B.repr x i|) (fun i => N (B i))
  have e : Real.sqrt (∑ i, |B.repr x i| ^ 2) = ‖x‖ := by
    simpa only [EuclideanSpace.norm_eq,Real.norm_eq_abs] using B.repr.norm_map x
  rwa [e] at r
abbrev BasisSchwarzBound := @p541_l18

theorem p541_l42 (h : NormLaws N) : Continuous N := by
  let K := Real.sqrt (∑ i, N (EuclideanSpace.basisFun (Fin n) ℝ i)^2)
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have q : Tendsto (fun y => ‖y-x‖*K) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))).norm.mul_const K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q (fun _ => dist_nonneg) ?_
  intro y
  dsimp only
  rw [Real.dist_eq]
  exact (theorem_8_1_5 h y x).trans (p541_l18 h _)
abbrev ArbitraryNormContinuous := @p541_l42

theorem p541_l45 [NeZero n] (h : NormLaws N) :
    ∃ a > 0, ∃ b > 0, (∃ u : E n, ‖u‖ = 1 ∧ N u = a) ∧
      (∃ v : E n, ‖v‖ = 1 ∧ N v = b) ∧ ∀ x, a * ‖x‖ ≤ N x ∧ N x ≤ b * ‖x‖ := by
  have ne : (sphere (0:E n) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have c := (p541_l42 h).continuousOn (s := sphere (0:E n) 1)
  obtain ⟨u,hu,l⟩ := (isCompact_sphere _ _).exists_isMinOn ne c
  obtain ⟨v,hv,r⟩ := (isCompact_sphere _ _).exists_isMaxOn ne c
  have pos (w : E n) (hw : w ∈ sphere 0 1) : 0 < N w := by
    refine lt_of_le_of_ne (h.1 _) fun e => ?_
    rw [(h.2.1 _).mp e.symm] at hw
    simp at hw
  refine ⟨_,pos u hu,_,pos v hv,⟨u,mem_sphere_zero_iff_norm.mp hu,rfl⟩,
    ⟨v,mem_sphere_zero_iff_norm.mp hv,rfl⟩,fun x => ?_⟩
  by_cases e : x = 0
  · simp [e,(h.2.1 0).2 rfl]
  have p := norm_pos_iff.mpr e
  have w : ‖x‖⁻¹ • x ∈ sphere (0:E n) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
  have q : N u ≤ N (‖x‖⁻¹ • x) ∧ N (‖x‖⁻¹ • x) ≤ N v := ⟨l w,r w⟩
  rwa [h.2.2.1,abs_of_pos (inv_pos.mpr p),inv_mul_eq_div,le_div_iff₀ p,div_le_iff₀ p] at q
abbrev SphereExtremaCompareNorms := @p541_l45

theorem theorem_8_1_22 [NeZero n] (h : NormLaws N) (k : NormLaws M) :
    Comparable (fun x y => N (x-y)) (fun x y => M (x-y)) := by
  obtain ⟨a,ha,b,hb,_,_,u⟩ := p541_l45 h
  obtain ⟨c,hc,d,hd,_,_,v⟩ := p541_l45 k
  refine ⟨a/d,by positivity,b/c,by positivity,fun x y => ?_⟩
  constructor
  · refine (mul_le_mul_of_nonneg_left (v (x-y)).2 (by positivity : 0 ≤ a/d)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    exact (u _).1
  refine (u _).2.trans ?_
  have l := mul_le_mul_of_nonneg_left (v (x-y)).1 (by positivity : 0 ≤ b/c)
  rwa [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at l
abbrev FiniteDimensionalNormEquivalence := @theorem_8_1_22
end Finite
end Trench.IntroductionToRealAnalysis.Chapter08
