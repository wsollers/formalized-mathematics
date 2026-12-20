import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Cauchy
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Comparison
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Metric Complex Filter InnerProductSpace
open scoped Topology ContDiff Real
variable {U : Set ℂ} {f : ℂ → ℂ} {u : ℂ → ℝ} {a : ℂ} {r : ℝ}

lemma circle_subset {s : ℝ} (p : 0 < s) (q : s < r) :
    sphere a s ⊆ ball a r \ {a} := fun z hz =>
  ⟨closedBall_subset_ball q (sphere_subset_closedBall hz),
    fun e => p.ne (by simpa [show z = a from e] using mem_sphere.mp hz)⟩

lemma puncture_integral (A : Contour) (s : A.K ⊆ ball a r \ {a})
    (d : DifferentiableOn ℂ f (ball a r \ {a})) {ρ : ℝ} (p : 0 < ρ) (q : ρ < r) :
    A.J f = A.index a * ∮ w in C(a,ρ), f w := by
  let B := ringPath a p
  have fit : B.K ⊆ ball a r \ {a} := by rw [show B.K = _ from ring_trace a p]; exact circle_subset p q
  have e := p206_l49 (A.difference B (A.index a)) (isOpen_ball.sdiff isClosed_singleton)
    (union_subset s fit) (by
      intro z hz
      rw [Contour.index_difference]
      by_cases t : z = a
      · subst z; simp [B,ring_index_in a p (mem_ball_self p)]
      have h : z ∉ ball a r := fun m => hz ⟨m,t⟩
      rw [A.index_ball (s.trans sdiff_subset) h,B.index_ball (fit.trans sdiff_subset) h,
        mul_zero,sub_zero]) d
  rw [← ring_integral a p]
  exact sub_eq_zero.mp e

def coeff (f : ℂ → ℂ) (a : ℂ) (k : ℕ) := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f a

theorem proposition_B_5 (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (hr : 0 < r) (s : ball a r ⊆ U) :
    ContDiffOn ℂ ∞ f U ∧ ∀ K ⊆ ball a r, IsCompact K →
      HasSumUniformlyOn (fun k z => coeff f a k * (z-a)^k) f K ∧
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ k, ∀ z ∈ K, ‖coeff f a k * (z-a)^k‖ ≤ b k := by
  refine ⟨d.contDiffOn o, fun K h c => ?_⟩
  obtain ⟨ρ,⟨p,q⟩,t⟩ := exists_pos_lt_subset_ball hr c.isClosed h
  have sum (x : ℂ) (hx : x ∈ ball a r) :
      HasSum (fun k => coeff f a k * (x-a)^k) (f x) := by
    apply (Complex.hasSum_taylorSeries_on_ball (d.mono s) hx).congr_fun
    intro k; simp only [smul_eq_mul,coeff]; ring
  have m := (sum (ρ+a) (by simp [mem_ball_iff_norm,abs_of_pos p,q])).summable.norm
  let b (k : ℕ) := ‖coeff f a k‖ * ρ^k
  have mb : Summable b := by simpa [b,norm_mul,norm_pow,abs_of_pos p] using m
  have le (k) (z) (hz : z ∈ K) : ‖coeff f a k * (z-a)^k‖ ≤ b k := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mem_ball_iff_norm.mp (t hz)).le _) (norm_nonneg _)
  exact ⟨(HasSumUniformlyOn.of_norm_le_summable mb le).congr_right
    (fun _ hz => (sum _ (h hz)).tsum_eq),b,mb,le⟩
abbrev TaylorOnOpenDisc := @proposition_B_5

theorem proposition_B_5_contour (d : DifferentiableOn ℂ f (ball a r)) (A : Contour)
    (s : A.K ⊆ ball a r \ {a}) (hr : 0 < r) (n : A.index a = 1) (k : ℕ) :
    coeff f a k = period⁻¹ * A.J (fun w => f w / (w-a)^(k+1)) := by
  have h := half_lt_self hr
  have d' : DifferentiableOn ℂ (fun w => f w / (w-a)^(k+1)) (ball a r \ {a}) :=
    (d.mono sdiff_subset).div ((differentiableOn_id.sub_const _).pow _) fun _ hw =>
      pow_ne_zero _ (sub_ne_zero.mpr hw.2)
  rw [puncture_integral A s d' (half_pos hr) h,n,one_mul,coeff,
    ← (Chapter00.p012_l04 isOpen_ball d (closedBall_subset_ball h) (half_pos hr) k).1,
    inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero k)]
  rfl
abbrev TaylorAlongIndexOneContour := @proposition_B_5_contour

theorem p207_l02 (hr : 0 < r) (d : DiffContOnCl ℂ f (ball a r))
    {M : ℝ} (b : ∀ z ∈ sphere a r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖coeff f a k‖ ≤ M / r^k := by
  have p : 0 < (k.factorial : ℝ) := by positivity
  rw [coeff,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ p,← mul_div_assoc]
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr d b
abbrev TaylorBoundOnCircle := @p207_l02

theorem p207_l05 {M : ℝ} {c : ℕ → ℂ} (hr : 0 < r) (b : ∀ k, ‖c k‖ ≤ M/r^k)
    {z : ℂ} (hz : z ∈ ball a r) : Summable (fun k => c k * (z-a)^k) := by
  have h := summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
    ((div_lt_one hr).mpr (mem_ball_iff_norm.mp hz))
  apply Summable.of_norm_bounded (h.mul_left M)
  intro k
  rw [norm_mul,norm_pow,div_pow]
  convert! mul_le_mul_of_nonneg_right (b k) (pow_nonneg (norm_nonneg (z-a)) k) using 1
  ring
abbrev ConverseCoefficientBound := @p207_l05

abbrev p207_l06 (f : ℂ → ℂ) := Differentiable ℂ f
abbrev Entire := p207_l06

theorem theorem_B_6 (d : Entire f) (b : Bornology.IsBounded (range f)) :
    ∃ c, ∀ z, f z = c := Differentiable.exists_const_forall_eq_of_bounded d b
abbrev BoundedEntireConstant := @theorem_B_6

theorem theorem_B_7 (h : Chapter00.Domain U) (d : DifferentiableOn ℂ f U)
    (ha : a ∈ U) (m : a ∈ closure ({z ∈ U | f z = 0} \ {a})) : EqOn f 0 U :=
  (d.analyticOnNhd h.1).eqOn_zero_of_preconnected_of_mem_closure h.2.isPreconnected ha
    (closure_mono (s := {z ∈ U | f z = 0} \ {a}) (t := {z | f z = 0} \ {a}) (fun _ t => ⟨t.1.2,t.2⟩) m)
abbrev AccumulatingZeros := @theorem_B_7

theorem proposition_B_8 (o : IsOpen U) : DifferentiableOn ℂ f U ↔
    ContDiffOn ℝ 1 f U ∧ ∀ z ∈ U, Chapter00.Dbar f z = 0 := by
  refine ⟨fun d => ?_,fun h => (Chapter00.p008_l03 o h.1).mpr h.2⟩
  have c := (d.contDiffOn (n := 1) o).restrict_scalars ℝ
  exact ⟨c,(Chapter00.p008_l03 o c).mp d⟩
abbrev CauchyRiemann := @proposition_B_8

theorem theorem_B_9 (h : Chapter00.Domain U) (d : DifferentiableOn ℂ f U)
    (n : ¬ ∃ c, ∀ z ∈ U, f z = c) : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) :=
  ((d.analyticOnNhd h.1).is_constant_or_isOpen h.2.isPreconnected).resolve_left n
abbrev OpenMapping := @theorem_B_9

abbrev p207_l31 := @Chapter00.p010_l16
abbrev HarmonicCoordinates := @p207_l31
abbrev p207_l32 := @isSimplyConnected_iff_exists_homotopy_refl_forall_mem
abbrev LoopContractionCriterion := @p207_l32

theorem p207_l34 (a : ℂ) (hr : 0 < r) : IsSimplyConnected (ball a r) := by
  haveI := (convex_ball a r).contractibleSpace ⟨a,mem_ball_self hr⟩
  exact (inferInstance : SimplyConnectedSpace (ball a r))
abbrev DiscSimplyConnected := @p207_l34

def p207_l37 (U : Set ℂ) (u v : ℂ → ℝ) := HarmonicOnNhd v U ∧
  DifferentiableOn ℂ (fun z => (u z : ℂ) + I * v z) U
abbrev HarmonicConjugate := p207_l37

theorem proposition_B_10 (o : IsOpen U) (s : IsSimplyConnected U) (h : HarmonicOnNhd u U) :
    ∃ v, HarmonicConjugate U u v := by
  obtain ⟨F,d,e⟩ := Chapter02.p079_l26 o s h
  refine ⟨fun z => (F z).im,(Chapter00.p010_l16 o d).2,d.congr ?_⟩
  intro z hz
  rw [← e hz]; exact (Chapter00.p006_l17 _).symm
abbrev SimplyConnectedConjugate := @proposition_B_10

theorem theorem_B_11_i (h : Chapter00.Domain U) (d : DifferentiableOn ℂ f U) (ha : a ∈ U)
    (m : IsLocalMax (norm ∘ f) a) : EqOn f (fun _ => f a) U :=
  (d.analyticOnNhd h.1).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const h.2.isPreconnected
    ha (Complex.eventually_eq_of_isLocalMax_norm
      ((eventually_mem_set.mpr (h.1.mem_nhds ha)).mono fun _ hz =>
        d.differentiableAt (h.1.mem_nhds hz)) m)
abbrev LocalMaximumModulus := @theorem_B_11_i
abbrev theorem_B_11_ii := @Chapter00.p009_l56
abbrev BoundaryMaximumModulus := @theorem_B_11_ii

theorem theorem_B_11_iii (h : Chapter00.Domain U) (d : HarmonicOnNhd u U) (ha : a ∈ U)
    (m : IsLocalMax u a ∨ IsLocalMin u a) : EqOn u (fun _ => u a) U := by
  classical
  have an : AnalyticOnNhd ℝ u U := fun _ hz => HarmonicAt.analyticAt (d _ hz)
  apply an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const h.2.isPreconnected ha
  have H : (if IsLocalMax u a then {z | u z ≤ u a} else {z | u a ≤ u z}) ∈ 𝓝 a := by
    split
    · exact ‹IsLocalMax u a›
    · exact m.resolve_left ‹¬ IsLocalMax u a›
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.1.mem_nhds ha) H)
  have b := mem_ball_self (x := a) p
  have h' := Chapter00.theorem_0_1_3 ⟨isOpen_ball,isConnected_ball p⟩
    (d.mono (s.trans inter_subset_left)) b
  have e : ∀ z ∈ ball a r, u z = u a := by
    by_cases t : IsLocalMax u a
    · rw [if_pos t] at s
      exact h' (.inl ⟨by rintro _ ⟨z,hz,rfl⟩; exact (s hz).2,fun _ l => l ⟨a,b,rfl⟩⟩)
    rw [if_neg t] at s
    exact h' (.inr ⟨by rintro _ ⟨z,hz,rfl⟩; exact (s hz).2,fun _ l => l ⟨a,b,rfl⟩⟩)
  exact (eventually_mem_set.mpr (ball_mem_nhds a p)).mono e
abbrev HarmonicLocalExtrema := @theorem_B_11_iii

private lemma maximum (h : Chapter00.Domain U) (b : Bornology.IsBounded U)
    (d : HarmonicOnNhd u U) (c : ContinuousOn u (closure U)) :
    ∃ z ∈ frontier U, IsMaxOn u (closure U) z := by
  obtain ⟨x,hx,m⟩ := b.isCompact_closure.exists_isMaxOn
    (h.2.nonempty.mono subset_closure) c
  by_cases p : x ∈ U
  · have e := theorem_B_11_iii h d p (.inl (show ∀ᶠ w in 𝓝 x, u w ≤ u x from
      (eventually_mem_set.mpr (h.1.mem_nhds p)).mono fun w hw => m (subset_closure hw)))
    obtain ⟨y,hy,_⟩ := Complex.exists_mem_frontier_isMaxOn_norm b h.2.nonempty
      (differentiable_const (c := (0 : ℂ))).diffContOnCl
    have eq : u y = u x := e.of_subset_closure c continuousOn_const subset_closure
      subset_rfl (frontier_subset_closure hy)
    exact ⟨y,hy,fun _ hz => (m hz).trans_eq eq.symm⟩
  exact ⟨x,⟨hx,fun i => p (interior_subset i)⟩,m⟩

theorem theorem_B_11_iv (h : Chapter00.Domain U) (b : Bornology.IsBounded U)
    (d : HarmonicOnNhd u U) (c : ContinuousOn u (closure U)) :
    (∃ z ∈ frontier U, IsMaxOn u (closure U) z) ∧
    ∃ z ∈ frontier U, IsMinOn u (closure U) z := by
  obtain ⟨z,hz,m⟩ := maximum h b d.neg c.neg
  exact ⟨maximum h b d c,z,hz,fun w hw => show u z ≤ u w from neg_le_neg_iff.mp (show -u w ≤ -u z from m hw)⟩
abbrev HarmonicBoundaryExtrema := @theorem_B_11_iv

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
