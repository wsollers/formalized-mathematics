import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Discs
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {U K : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {p q : ℂ} {k : ℕ}

lemma lowerNorm (h : IsCompact K) (d : ContinuousOn f K) (n : ∀ z ∈ K, f z ≠ 0) :
    ∃ δ > (0:ℝ), ∀ z ∈ K, δ ≤ ‖f z‖ := by
  rcases K.eq_empty_or_nonempty with rfl|j
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨z,hz,m⟩ := h.exists_isMinOn j d.norm
  exact ⟨_,norm_pos_iff.mpr (n z hz),fun _ hw => m hw⟩

lemma limitHolo (o : IsOpen U) (d : ∀ n, Holomorphic (F n) U) (l : CompactLimit F f U) :
    Holomorphic f U :=
  (p027_l15 o).mpr (theorem_3_4_5 o l fun n => (p027_l15 o).mp (d n)).1

theorem theorem_5_4_6 (o : IsOpen U) (d : ∀ n, Holomorphic (F n) U) (l : CompactLimit F f U)
    {A : List (ℤ × Track U)} (a : UnitCycle A) (u : NullIn A U)
    (n : ∀ z ∈ trace A, f z ≠ 0) :
    ∀ᶠ i in atTop, count (F i) (Filled A) = count f (Filled A) ∧
      ∀ z ∈ trace A, F i z ≠ 0 := by
  have b := limitHolo o d l
  obtain ⟨δ,h,m⟩ := lowerNorm (traceCompact A) ((proposition_2_1_3 b).mono (traceSubset A)) n
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (l _ (traceSubset A) (traceCompact A)) δ h] with i hi
  have E (z) (hz : z ∈ trace A) : ‖f z-F i z‖ < ‖f z‖ :=
    by rw [← dist_eq_norm]; exact (hi z hz).trans_le (m z hz)
  exact ⟨(p139_l45 o a u b (d i) E).symm,fun z hz v => by simpa [v] using E z hz⟩
abbrev Hurwitz := @theorem_5_4_6

private def halfPeriod (n : ℤ) : ℂ := ((2*(n:ℝ)+1)*Real.pi/2 : ℝ)

private lemma cosineFiber (z : ℂ) : cos z = 0 ↔ ∃ n : ℤ, z = halfPeriod n := by
  rw [Complex.cos_eq_zero_iff]
  simp [halfPeriod]

private lemma periodRange (k : ℕ) (n : ℤ) :
    (‖halfPeriod n‖ < Real.pi*k ↔ -(k:ℤ) ≤ n ∧ n < (k:ℤ)) ∧
    ‖halfPeriod n‖ ≠ Real.pi*k := by
  rw [halfPeriod,norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2),
    show |2*(n:ℝ)+1| * Real.pi/2 = Real.pi*(|2*(n:ℝ)+1|/2) by ring,
    mul_lt_mul_iff_right₀ Real.pi_pos,div_lt_iff₀ (by norm_num : (0:ℝ) < 2),abs_lt]
  constructor
  · norm_cast; omega
  intro h
  have b := (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp
    (mul_left_cancel₀ Real.pi_pos.ne' h)
  rcases le_total 0 (2*(n:ℝ)+1) with j|j
  · rw [abs_of_nonneg j] at b
    norm_cast at b
    omega
  rw [abs_of_nonpos j] at b
  norm_cast at b
  omega

private lemma cosineMass (h : 0 < k) :
    count cos (ball 0 (Real.pi*k)) = 2*(k:ℤ) ∧
    ∀ z ∈ sphere (0:ℂ) (Real.pi*k), cos z ≠ 0 := by
  classical
  have b (z) (hz : z ∈ sphere (0:ℂ) (Real.pi*k)) : cos z ≠ 0 := by
    intro e
    obtain ⟨n,rfl⟩ := (cosineFiber z).mp e
    exact (periodRange k n).2 (by simpa [mem_sphere] using hz)
  have d : Holomorphic cos univ := fun z _ => differentiable_cos z
  have j := (discSupport isOpen_univ (by positivity) (subset_univ _) d b).2.1
  let S := Finset.Ico (-(k:ℤ)) k
  have E : support cos (ball 0 (Real.pi*k)) = S.image halfPeriod := by
    ext z
    rw [j,Finset.mem_image,cosineFiber,mem_ball_zero_iff]
    constructor
    · rintro ⟨a,n,rfl⟩
      exact ⟨n,Finset.mem_Ico.mpr ((periodRange k n).1.mp a),rfl⟩
    rintro ⟨n,hn,rfl⟩
    exact ⟨(periodRange k n).1.mpr (Finset.mem_Ico.mp hn),n,rfl⟩
  have m (z) (hz : z ∈ support cos (ball 0 (Real.pi*k))) : multiplicity cos z = 1 := by
    have u := ((j z).mp hz).2
    have n : deriv cos z ≠ 0 := by
      rw [Complex.deriv_cos]
      rcases Complex.cos_eq_zero_iff_sin_eq.mp u with l|l <;> simp [l]
    have a := analytic isOpen_univ d z trivial
    have v : SimpleZero cos z := ⟨one_pos,a,by
      simpa using a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero u n⟩
    simpa using p136_l56_zero v
  have i : Function.Injective halfPeriod := by
    intro x y u
    have v := ofReal_injective u
    have l := mul_right_cancel₀ Real.pi_pos.ne' ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp v)
    exact_mod_cast (show (x:ℝ) = y by linarith)
  refine ⟨?_,b⟩
  rw [count,Finset.sum_congr rfl m,Finset.sum_const,nsmul_eq_mul,mul_one,E,
    Finset.card_image_of_injective S i,Int.card_Ico]
  omega

def cosinePartial (d : ℕ) (z : ℂ) :=
  ∑ n ∈ Finset.range (d+1), (-1)^n*z^(2*n)/(Nat.factorial (2*n):ℂ)

private lemma cosineLimit : CompactLimit cosinePartial cos univ := by
  intro K _ c
  obtain ⟨M,m⟩ := c.isBounded.exists_norm_le
  let G := fun (n : ℕ) (z : ℂ) => (-1)^n*z^(2*n)/(Nat.factorial (2*n):ℂ)
  have H := tendstoUniformlyOn_tsum_nat (f := G) (s := K) (Complex.hasSum_cos (M:ℂ)).summable.norm
    (by
      intro n z hz
      simp only [G,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_real,
        Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((m z hz).trans (le_abs_self _)) _) (norm_nonneg _))
  have E : (fun z => ∑' n, G n z) = cos := funext fun z => (Complex.hasSum_cos z).tsum_eq
  rw [E] at H
  exact fun V hV => (tendsto_add_atTop_nat 1).eventually (H V hV)

theorem example_5_4_7 (h : 0 < k) :
    ∀ᶠ d in atTop, count (cosinePartial d) (ball 0 (Real.pi*k)) = 2*(k:ℤ) := by
  have D (d : ℕ) : Holomorphic (cosinePartial d) univ := by
    intro x _
    unfold cosinePartial
    fun_prop
  obtain ⟨a,n,e⟩ := circleData (by positivity) (subset_univ (closedBall (0:ℂ) (Real.pi*k)))
  have L := theorem_5_4_6 isOpen_univ D cosineLimit a n (by rw [roundTrace]; exact (cosineMass h).2)
  rw [e,(cosineMass h).1] at L
  exact L.mono fun _ v => v.1
abbrev CosineTruncationCount := @example_5_4_7

lemma smallZeroDisc (h : U ∈ 𝓝 p) (n : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0) :
    ∃ r > (0:ℝ), closedBall p r ⊆ U ∧ ∀ z ∈ closedBall p r, f z = 0 → z = p := by
  obtain ⟨r,t,s⟩ := nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr h).and (eventually_nhdsWithin_iff.mp n))
  exact ⟨r,t,fun _ hz => (s hz).1,fun _ hz e => by_contra fun j => (s hz).2 j e⟩

lemma sphereAvoids {r : ℝ} (h : 0 < r)
    (n : ∀ z ∈ closedBall p r, f z = 0 → z = p) : ∀ z ∈ sphere p r, f z ≠ 0 := by
  intro z hz e
  rw [n z (sphere_subset_closedBall hz) e,mem_sphere,dist_self] at hz
  exact h.ne hz

theorem p143_l03 (o : IsOpen U) (d : ∀ n, Holomorphic (F n) U) (l : CompactLimit F f U)
    (hp : p ∈ U) (v : ZeroOfOrder f p k) :
    ∀ V ∈ 𝓝 p, ∃ r > (0:ℝ), closedBall p r ⊆ U ∩ V ∧
      ∀ᶠ i in atTop, count (F i) (ball p r) = k ∧ ∀ z ∈ sphere p r, F i z ≠ 0 := by
  intro V hv
  obtain ⟨r,h,s,b⟩ := smallZeroDisc (inter_mem (o.mem_nhds hp) hv) (zeroGerm v)
  have m := s.trans inter_subset_left
  obtain ⟨a,t,e⟩ := circleData h m
  have L := theorem_5_4_6 o d l a t (by rw [roundTrace]; exact sphereAvoids h b)
  rw [e,roundTrace,countOnly (mem_ball_self h)
    (fun z hz => analytic o (limitHolo o d l) z (m (ball_subset_closedBall hz))) v
    (fun z hz => b z (ball_subset_closedBall hz))] at L
  exact ⟨r,h,s,L⟩
abbrev LocalHurwitz := @p143_l03

lemma nearbyRoots (o : IsOpen U) (c : IsPreconnected U) (d : ∀ n, Holomorphic (F n) U)
    (l : CompactLimit F f U) (hp : p ∈ U) (e : f p = q) (b : ¬∀ z ∈ U, f z = q)
    {V : Set ℂ} (h : V ∈ 𝓝 p) :
    ∀ᶠ i in atTop, ∃ z ∈ U ∩ V, F i z = q := by
  have D (i) : Holomorphic (fun z => F i z-q) U := fun z hz => (d i z hz).sub_const _
  have L : CompactLimit (fun i z => F i z-q) (fun z => f z-q) U := by
    intro S s k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε a
    simpa only [dist_sub_right] using Metric.tendstoUniformlyOn_iff.mp (l S s k) ε a
  obtain ⟨k,v⟩ := ((p122_l05 o c (limitHolo o D L)).resolve_left fun m =>
    b fun z hz => sub_eq_zero.mp (m hz)) p hp (sub_eq_zero.mpr e)
  obtain ⟨r,_,s,m⟩ := p143_l03 o D L hp v V h
  filter_upwards [m] with i hi
  obtain ⟨z,hz,w⟩ := countExists
    (fun z hz => analytic o (D i) z (s (ball_subset_closedBall hz)).1)
    (by rw [hi.1]; exact_mod_cast v.1.ne')
  exact ⟨z,s (ball_subset_closedBall hz),sub_eq_zero.mp w⟩

abbrev p143_l16 (f : ℂ → ℂ) (U : Set ℂ) := InjOn f U
abbrev Univalent := p143_l16

theorem corollary_5_4_9 (o : IsOpen U) (c : IsPreconnected U) (d : ∀ n, Holomorphic (F n) U)
    (l : CompactLimit F f U) (i : ∀ n, InjOn (F n) U) :
    InjOn f U ∨ ∃ w, ∀ z ∈ U, f z = w := by
  refine or_iff_not_imp_right.mpr fun b x hx y hy e => ?_
  by_contra j
  obtain ⟨S,T,s,t,hS,hT,h⟩ := t2_separation j
  have a := nearbyRoots o c d l hx e (fun m => b ⟨_,m⟩) (s.mem_nhds hS)
  have u := nearbyRoots o c d l hy rfl (fun m => b ⟨_,m⟩) (t.mem_nhds hT)
  obtain ⟨n,⟨z,hz,m⟩,⟨w,hw,r⟩⟩ := (a.and u).exists
  exact Set.disjoint_left.mp h hz.2 ((i n hz.1 hw.1 (m.trans r.symm)).symm ▸ hw.2)
abbrev UnivalentLimit := @corollary_5_4_9

theorem exercise_5_4_14 (o : IsOpen U) (c : IsPreconnected U) (d : ∀ n, Holomorphic (F n) U)
    (l : CompactLimit F f U) (i : ∀ n, ∀ z ∈ U, F n z ≠ 0) :
    (∀ z ∈ U, f z ≠ 0) ∨ ∀ z ∈ U, f z = 0 := by
  refine or_iff_not_imp_right.mpr fun b z hz e => ?_
  obtain ⟨n,w,hw,a⟩ := (nearbyRoots o c d l hz e b univ_mem).exists
  exact i n w hw.1 a
abbrev ZeroFreeLimit := @exercise_5_4_14

theorem exercise_5_4_14_examples (U : Set ℂ) :
    ∀ c ∈ ({0,1} : Set ℂ), ∃ F : ℕ → ℂ → ℂ, CompactLimit F (fun _ => c) U ∧
      ∀ n, Holomorphic (F n) U ∧ ∀ z ∈ U, F n z ≠ 0 := by
  rintro c (rfl|hc)
  · refine ⟨fun n _ => ((n:ℂ)+1)⁻¹,fun K _ _ => ?_,fun n =>
      ⟨fun _ _ => differentiableAt_const _,fun _ _ => inv_ne_zero ?_⟩⟩
    · have l := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div] using (Complex.continuous_ofReal.continuousAt.tendsto.comp l).tendstoUniformlyOn_const K
    exact_mod_cast (Nat.succ_ne_zero n)
  obtain rfl : c = 1 := hc
  exact ⟨fun _ _ => 1,fun K _ _ => tendsto_const_nhds.tendstoUniformlyOn_const K,
    fun _ => ⟨fun _ _ => differentiableAt_const _,fun _ _ => one_ne_zero⟩⟩
abbrev ZeroFreeLimitExamples := exercise_5_4_14_examples

theorem exercise_5_4_15_a (d : ∀ n, Holomorphic (F n) (ball 0 1))
    (l : CompactLimit F f (ball 0 1))
    (u : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n => count (F n) (ball 0 r)) atTop atTop) :
    EqOn f 0 (ball 0 1) := by
  have D := limitHolo isOpen_ball d l
  by_contra b
  have v : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 := by
    by_contra! e
    exact b ((analytic isOpen_ball D).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self one_pos) e)
  obtain ⟨r,h,s,m⟩ := smallZeroDisc (ball_mem_nhds (0:ℂ) one_pos) v
  obtain ⟨a,t,j⟩ := circleData h s
  have E := theorem_5_4_6 isOpen_ball d l a t (by rw [roundTrace]; exact sphereAvoids h m)
  rw [j] at E
  have r1 : r < 1 := by
    have H := s (show (r:ℂ) ∈ closedBall (0:ℂ) r by simp [mem_closedBall,abs_of_pos h])
    simpa [mem_ball,abs_of_pos h] using H
  obtain ⟨i,⟨a,_⟩,q⟩ := (E.and ((u r h r1).eventually (eventually_gt_atTop (count f (ball 0 r))))).exists
  exact q.ne a.symm
abbrev DivergentCountsForceZero := @exercise_5_4_15_a

theorem exercise_5_4_16 (d : ∀ n, Holomorphic (F n) univ) (l : CompactLimit F f univ)
    (b : ¬∀ z, f z = 0) (m : ∀ n z, F n z = 0 → z.im = 0) :
    ∀ z, f z = 0 → z.im = 0 := by
  intro z hz
  by_contra j
  obtain ⟨n,w,hw,e⟩ := (nearbyRoots isOpen_univ isPreconnected_univ d l (mem_univ z) hz
    (fun a => b fun x => a x trivial) (continuous_im.continuousAt.eventually
      (isOpen_ne.mem_nhds j))).exists
  exact hw.2 (m n w e)
abbrev RealZerosPersist := @exercise_5_4_16

theorem exercise_5_4_17 (o : IsOpen U) (c : IsPreconnected U) (d : ∀ n, Holomorphic (F n) U)
    (l : CompactLimit F f U) (hp : p ∈ U) (e : f p = q) (b : ¬∀ z ∈ U, f z = q) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ U) ∧ Tendsto z atTop (𝓝 p) ∧ ∀ᶠ n in atTop, F n (z n) = q := by
  classical
  let S := fun n => {z ∈ U | F n z = q}
  have A (n) : ∃ z ∈ U, (S n).Nonempty → z ∈ S n ∧
      dist p z < infDist p (S n) + 1/((n:ℝ)+1) := by
    by_cases h : (S n).Nonempty
    · obtain ⟨z,hz,m⟩ := (infDist_lt_iff h).mp
        (lt_add_of_pos_right (infDist p (S n)) (show 0 < 1/((n:ℝ)+1) by positivity))
      exact ⟨z,hz.1,fun _ => ⟨hz,m⟩⟩
    exact ⟨p,hp,fun j => (h j).elim⟩
  choose z hz a using A
  refine ⟨z,hz,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [nearbyRoots o c d l hp e b (ball_mem_nhds p (half_pos he)),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos he))]
      with n hn hn'
    obtain ⟨w,hw,r⟩ := hn
    have t : w ∈ S n := ⟨hw.1,r⟩
    have u := (a n ⟨w,t⟩).2
    have v := infDist_le_dist_of_mem (x := p) t
    have j := mem_ball.mp hw.2
    rw [dist_comm] at j ⊢
    linarith
  filter_upwards [nearbyRoots o c d l hp e b univ_mem] with n hn
  obtain ⟨w,hw,r⟩ := hn
  exact (a n ⟨w,hw.1,r⟩).1.2
abbrev SelectConvergentRoots := @exercise_5_4_17

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
