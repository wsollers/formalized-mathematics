import Zorich.MathematicalAnalysis1.Chapter06.Means
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalAverage

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
variable {a b x y C m M : ℝ} {f g : ℝ → ℝ}

-- 375:19-73 claim AbelTransformation | (6.28–29) A 0 = 0 for ordinary partial sums. Indices here start at zero.
theorem p375_l19 (A v : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (A (i+1)-A i)*v i =
      A (n+1)*v n - A 0*v 0 + ∑ i ∈ Finset.range n, A (i+1)*(v i-v (i+1)) := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]; ring

-- 375:75-376:15 lemma AbelBounds | (6.30) Nonnegative decreasing weights; no sign assumption on partial sums.
theorem lemma_6_2_2 (A v : ℕ → ℝ) (n : ℕ) (h : A 0 = 0)
    (s : ∀ i ≤ n, A (i+1) ∈ Icc m M) (u : 0 ≤ v n) (d : ∀ i < n, v (i+1) ≤ v i) :
    (∑ i ∈ Finset.range (n+1), (A (i+1)-A i)*v i) ∈ Icc (m*v 0) (M*v 0) := by
  have E (c : ℝ) : c*v 0 = c*v n + ∑ i ∈ Finset.range n, c*(v i-v (i+1)) := by
    rw [← Finset.mul_sum,Finset.sum_range_sub']; ring
  rw [p375_l19,h,zero_mul,sub_zero]
  constructor
  · rw [E m]
    exact add_le_add (mul_le_mul_of_nonneg_right (s n le_rfl).1 u)
      (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (s i (Finset.mem_range.mp hi).le).1 (sub_nonneg.mpr (d i (Finset.mem_range.mp hi))))
  · rw [E M]
    exact add_le_add (mul_le_mul_of_nonneg_right (s n le_rfl).2 u)
      (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (s i (Finset.mem_range.mp hi).le).2 (sub_nonneg.mpr (d i (Finset.mem_range.mp hi))))

-- 376:16-74 lemma ContinuousAccumulation | (6.31) Continuity on the whole segment, not differentiability everywhere.
theorem lemma_6_2_3 (h : Proper f a b) : ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
  simpa [uIcc_of_le h.1.le] using continuousOn_primitive_interval' (bridge h).1 left_mem_uIcc

-- 376:25-72 estimate AccumulationBound | (6.32) Both signs of the displacement.
theorem p376_l25 (h : Proper f a b) (B : ∀ t ∈ Icc a b, |f t| ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(∫ t in a..y, f t)-(∫ t in a..x, f t)| ≤ C*|y-x| := by
  have J := p372_l06 h a (left_mem_Icc.mpr h.1.le) x hx y hy
  dsimp only at J
  rw [J,add_sub_cancel_left]
  simpa using norm_integral_le_of_norm_le_const (a := x) (b := y) (f := f) (C := C)
    (fun t ht => by simpa using B t (ordConnected_Icc.uIcc_subset hx hy (uIoc_subset_uIcc ht)))

-- 375:25-32 open p375_l25 | An arbitrary l..m cannot equal 1..n. The correction (6.28) uses the latter throughout.
-- 375:25-32 counterexample AbelIndexMismatch | Already [2,2] drops the first unit term of [1,2].
theorem p375_l25_obstruction :
    (∑ _i ∈ Finset.Icc 2 2, (1:ℝ)) ≠ ∑ _i ∈ Finset.Icc (1:ℕ) 2, (1:ℝ) := by norm_num
-- 377:37-71 open p377_l37 | The first displayed bound replaces the left sample by the right. With g(0)=1 and g(x)=0 for x>0, f=1, the estimate fails on the single cell [0,1].
-- 377:37-71 counterexample RightSampleFailure | The jump at the origin contributes one for the left reference and zero for the right.
theorem p377_l37_obstruction : ∃ g : ℝ → ℝ, Proper g 0 1 ∧ AntitoneOn g (Icc 0 1) ∧
    ¬ |∫ x in (0:ℝ)..1, g x-g 0| ≤ ∫ x in (0:ℝ)..1, |g x-g 1| := by
  let g (x : ℝ) : ℝ := if x = 0 then 1 else 0
  have k : AntitoneOn g (Icc 0 1) := by
    intro x hx y hy h; dsimp [g]; split_ifs <;> try norm_num
    exact ‹x ≠ 0› (by linarith [hx.1])
  refine ⟨g,corollary_6_1_3 zero_lt_one (.inr k),k,?_⟩
  rw [integral_of_le zero_le_one,integral_of_le zero_le_one]
  have u (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : g x = 0 := if_neg hx.1.ne'
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (-1:ℝ))
    (fun x hx => by dsimp only; rw [u x hx]; norm_num [g]),
    setIntegral_congr_fun measurableSet_Ioc (f := fun x => |g x-g 1|) (g := fun _ => (0:ℝ))
    (fun x hx => by dsimp only; rw [u x hx]; norm_num [g])]
  norm_num

-- 377:37-71 correction FrozenLeftEstimate | On each cell retain its left endpoint in the absolute value.
theorem p377_l37_corrected (h : Proper g a b) (p : Division a b) {i} (hi : i < p.n)
    (B : ∀ t ∈ Icc a b, |f t| ≤ C) :
    |∫ t in p.x i..p.x (i+1), (g t-g (p.x i))*f t| ≤ spread g p i*C*dx p i := by
  have k := p.inc i hi
  have u := norm_integral_le_of_norm_le_const (a := p.x i) (b := p.x (i+1))
    (f := fun t => (g t-g (p.x i))*f t) (C := spread g p i*C) (by
      intro t ht
      rw [uIoc_of_le k.le] at ht
      have z := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((p356_l50 (proposition_6_1_1 h) p hi).1
        ⟨t,z,_,left_mem_Icc.mpr k.le,rfl⟩) (B t (inside p hi z)) (abs_nonneg _)
        ((abs_nonneg _).trans ((p356_l50 (proposition_6_1_1 h) p hi).1
          ⟨t,z,_,left_mem_Icc.mpr k.le,rfl⟩)))
  simpa [dx,abs_of_pos (sub_pos.mpr k)] using u

def frozen (f g : ℝ → ℝ) (p : Division a b) :=
  ∑ i ∈ Finset.range p.n, ((∫ t in a..p.x (i+1), f t)-(∫ t in a..p.x i, f t))*g (p.x i)

lemma node_mem (p : Division a b) {i} (hi : i ≤ p.n) : p.x i ∈ Icc a b :=
  ⟨by simpa [p.first] using nodes p (Nat.zero_le i) hi,by simpa [p.last] using nodes p hi le_rfl⟩

-- 377:9-378:21 claim FrozenLimit | (6.34–35) Subtract the left-frozen contribution from each exact cell increment; sum absolute remainder bounds.
theorem p377_l72 (h : Proper f a b) (k : Proper g a b) :
    Tendsto (fun q : Tagged a b => frozen f g q.p) (FineFilter a b) (𝓝 (∫ t in a..b, f t*g t)) := by
  obtain ⟨D,B⟩ := proposition_6_1_1 h
  have P := proposition_6_1_4_e h k
  have A := left_mem_Icc.mpr h.1.le
  have L := (((proposition_6_1_2_prime k.1).mp k).2).mul_const D
  rw [zero_mul] at L
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [L.eventually (gt_mem_nhds he)] with q hq
  let p := q.p
  let F (x : ℝ) := ∫ t in a..x, f t*g t
  have T : (∫ t in a..b, f t*g t) = ∑ i ∈ Finset.range p.n, (F (p.x (i+1))-F (p.x i)) := by
    rw [telescope]; simp [F]
  rw [Real.dist_eq,abs_sub_comm,T,frozen,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ hq
  unfold weight
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have r := Finset.mem_range.mp hi
  have u := node_mem p r.le
  have v := node_mem p r
  have sub (w : ℝ → ℝ) (hw : Proper w a b) :
      (∫ t in a..p.x (i+1), w t)-(∫ t in a..p.x i, w t) = ∫ t in p.x i..p.x (i+1), w t := by
    have J := p372_l06 hw a A _ u _ v
    dsimp only at J
    rw [J,add_sub_cancel_left]
  have R := p377_l37_corrected k p r B
  have fi := (bridge (proposition_6_1_4_d h u.1 v.2 (p.inc i r))).1
  have pi := (bridge (proposition_6_1_4_d P u.1 v.2 (p.inc i r))).1
  change |(F (p.x (i+1))-F (p.x i)) - ((∫ t in a..p.x (i+1), f t)-(∫ t in a..p.x i, f t))*g (p.x i)| ≤ _
  change IntervalIntegrable (fun t => f t*g t) _ _ _ at pi
  simp only [F,sub f h,sub (fun t => f t*g t) P,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub pi (fi.mul_const _)]
  convert! R using 1
  · congr 2; ext t; ring
  · ring

-- 376:76-378:62 lemma BonnetDecreasing | (6.33),(6.36–37) Pass Abel's enclosure through the limit into the closed scaled primitive image.
theorem lemma_6_2_4 (h : Proper f a b) (k : Proper g a b) (d : AntitoneOn g (Icc a b))
    (s : ∀ t ∈ Icc a b, 0 ≤ g t) :
    ∃ x ∈ Icc a b, (∫ t in a..b, f t*g t) = g a * ∫ t in a..x, f t := by
  haveI := fine_ne h.1
  let F (x : ℝ) := ∫ t in a..x, f t
  have K := isCompact_Icc.image_of_continuousOn (lemma_6_2_3 h)
  have N := (nonempty_Icc.mpr h.1.le).image F
  let m := sInf (F '' Icc a b)
  let M := sSup (F '' Icc a b)
  have U : MapsTo F (Icc a b) (Icc m M) := fun t ht =>
    ⟨csInf_le K.bddBelow ⟨t,ht,rfl⟩,le_csSup K.bddAbove ⟨t,ht,rfl⟩⟩
  have ha := left_mem_Icc.mpr h.1.le
  have H : (∫ t in a..b, f t*g t) ∈ Icc (m*g a) (M*g a) := by
    apply isClosed_Icc.mem_of_tendsto (p377_l72 h k)
    apply Eventually.of_forall
    intro q
    let p := q.p
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero p.pos.ne'
    have Z := lemma_6_2_2 (m := m) (M := M) (F ∘ p.x) (g ∘ p.x) n
      (by simp [F,p.first]) (fun i hi => U (node_mem p (by omega)))
      (s _ (node_mem p (by omega))) (fun i hi => d (node_mem p (by omega))
        (node_mem p (by omega)) (p.inc i (by omega)).le)
    change frozen f g p ∈ _
    simpa [frozen,hn,Function.comp_def,p.first,F] using Z
  obtain ⟨z,hz,e⟩ := ratio ((U ha).1.trans (U ha).2) H (s a ha)
  obtain ⟨x,hx,rfl⟩ := (isPreconnected_Icc.image F (lemma_6_2_3 h)).Icc_subset
    (K.sInf_mem N) (K.sSup_mem N) hz
  exact ⟨x,hx,e.trans (mul_comm _ _)⟩
-- 379:4-6 open p379_l04 | The complement of a nondecreasing function at the right endpoint is nonincreasing, not nondecreasing.
-- 379:4-6 counterexample ComplementDirection | The identity on the unit interval disproves the printed direction.
theorem p379_l04_obstruction : MonotoneOn id (Icc (0:ℝ) 1) ∧
    ¬ MonotoneOn (fun x => 1-x) (Icc (0:ℝ) 1) :=
  ⟨monotone_id.monotoneOn _,fun h => by
    have := h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    norm_num at this⟩

-- 379:4-38 correction BonnetWeights | Both corrected choices are nonnegative and decreasing.
theorem p379_l04_corrected (u : MonotoneOn g (Icc a b)) :
    AntitoneOn (fun x => g b-g x) (Icc a b) ∧ ∀ x ∈ Icc a b, 0 ≤ g b-g x :=
  ⟨fun _ hx _ hy e => sub_le_sub_left (u hx hy e) _,
    fun _ hx => sub_nonneg.mpr (u hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2)⟩

-- 378:63-379:39 theorem SecondMean | (6.38–39) Subtract the terminal weight with the sign that makes the remainder decreasing.
theorem theorem_6_2_6 (h : Proper f a b) (k : Proper g a b)
    (d : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)) :
    ∃ x ∈ Icc a b, (∫ t in a..b, f t*g t) =
      g a*(∫ t in a..x, f t) + g b*(∫ t in x..b, f t) := by
  have A := left_mem_Icc.mpr h.1.le
  have B := right_mem_Icc.mpr h.1.le
  have P := (bridge (proposition_6_1_4_e h k)).1
  have Q := (bridge h).1.mul_const (g b)
  change IntervalIntegrable (fun t => f t*g t) _ _ _ at P
  rcases d with u|u
  · obtain ⟨D,S⟩ := p379_l04_corrected u
    obtain ⟨x,hx,e⟩ := lemma_6_2_4 h (corollary_6_1_3 h.1 (.inr D)) D S
    simp only [mul_sub,intervalIntegral.integral_sub Q P,intervalIntegral.integral_mul_const] at e
    refine ⟨x,hx,?_⟩
    have J := p372_l06 h a A x hx b B
    dsimp only at J
    rw [J] at e
    nlinarith
  · have D : AntitoneOn (fun x => g x-g b) (Icc a b) :=
      fun _ hx _ hy t => sub_le_sub (u hx hy t) le_rfl
    obtain ⟨x,hx,e⟩ := lemma_6_2_4 h (corollary_6_1_3 h.1 (.inr D)) D
      (fun _ hx => sub_nonneg.mpr (u hx B hx.2))
    simp only [mul_sub,intervalIntegral.integral_sub P Q,intervalIntegral.integral_mul_const] at e
    refine ⟨x,hx,?_⟩
    have J := p372_l06 h a A x hx b B
    dsimp only at J
    rw [J] at e
    nlinarith

-- 379:41-48 exercise PositiveAtOnePoint | Intersect an open positivity neighborhood with the interior; endpoints belong to its closure.
theorem exercise_6_2_1_a (h : Proper f a b) (s : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hx : x ∈ Icc a b) (c : ContinuousWithinAt f (Icc a b) x) (p : 0 < f x) :
    0 < ∫ t in a..b, f t := by
  have H : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [uIoc_of_le h.1.le]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => s t (Ioc_subset_Icc_self ht))
  apply (integral_pos_iff_support_of_nonneg_ae' H (bridge h).1).mpr
  obtain ⟨U,ho,hx',hu⟩ := mem_nhdsWithin.mp (c (Ioi_mem_nhds p))
  have hx'' : x ∈ closure (Ioo a b) := by rwa [closure_Ioo h.1.ne]
  have ne := (mem_closure_iff.mp hx'') U ho hx'
  exact ⟨h.1,lt_of_lt_of_le ((ho.inter isOpen_Ioo).measure_pos volume ne)
    (measure_mono fun t ht => ⟨(show 0 < f t from hu ⟨ht.1,Ioo_subset_Icc_self ht.2⟩).ne',
      Ioo_subset_Ioc_self ht.2⟩)⟩

-- 379:49-52 exercise ZeroIntegral | Nonnegative integrable functions of zero integral vanish almost everywhere.
theorem exercise_6_2_1_b (h : Proper f a b) (s : ∀ x ∈ Icc a b, 0 ≤ f x)
    (u : (∫ x in a..b, f x) = 0) : f =ᵐ[volume.restrict (Icc a b)] 0 := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (integral_eq_zero_iff_of_le_of_nonneg_ae h.1.le
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => s x (Ioc_subset_Icc_self hx)))
    (bridge h).1).mp u

-- 379:53-56 exercise InteriorBounds | Take m and M to be any bounds on the open interval, in particular its image infimum and supremum.
theorem exercise_6_2_2_a (h : Proper f a b) (s : MapsTo f (Ioo a b) (Icc m M)) :
    ∃ y ∈ Icc m M, (∫ x in a..b, f x) = y*(b-a) := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr h.1
  apply ratio ((s hx).1.trans (s hx).2) _ (sub_nonneg.mpr h.1.le)
  constructor
  · simpa [mul_comm] using integral_mono_on_of_le_Ioo h.1.le intervalIntegrable_const (bridge h).1
      (fun _ hy => (s hy).1)
  · simpa [mul_comm] using integral_mono_on_of_le_Ioo h.1.le (bridge h).1 intervalIntegrable_const
      (fun _ hy => (s hy).2)

-- 379:57-60 exercise InteriorMean | Apply the set mean theorem to the open interval itself.
theorem exercise_6_2_2_b (hab : a < b) (h : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Ioo a b, (∫ t in a..b, f t) = f x*(b-a) := by
  rw [integral_of_le hab.le,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have k := exists_eq_const_mul_setIntegral_of_nonneg (μ := volume) (g := fun _ => (1:ℝ))
    (isConnected_Ioo hab) measurableSet_Ioo (h.mono Ioo_subset_Icc_self)
    (integrableOn_const measure_Ioo_lt_top.ne)
    (by simpa using (h.integrableOn_Icc.mono_set Ioo_subset_Icc_self)) (fun _ _ => zero_le_one)
  simpa [Real.volume_real_Ioo_of_le hab.le] using k

lemma root_volume {c y : ℝ} (h : 0 < c) (u : 0 ≤ y) :
    Tendsto (fun n : ℕ => (c*y^n)^(1/(n:ℝ))) atTop (𝓝 y) := by
  have L : Tendsto (fun n : ℕ => c^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl h.ne')
  have R := L.mul_const y
  rw [one_mul] at R
  apply R.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.mul_rpow h.le (pow_nonneg u _),one_div,Real.pow_rpow_inv_natCast u hn.ne']

-- 379:61-70 exercise IntegralPowerMaximum | A positive level below the maximum persists on a nondegenerate subinterval, even for an endpoint maximum. The nth root of either fixed length tends to one.
theorem exercise_6_2_3 (hab : a < b) (H : ContinuousOn f (Icc a b))
    (P : ∀ x ∈ Icc a b, 0 ≤ f x) (K : IsGreatest (f '' Icc a b) M) :
    Tendsto (fun n : ℕ => (∫ x in a..b, f x^n)^(1/(n:ℝ))) atTop (𝓝 M) := by
  obtain ⟨x,hx,E⟩ := K.1
  have z := (P x hx).trans E.le
  have V (n : ℕ) : IntervalIntegrable (fun t => f t^n) volume a b :=
    (H.pow n).intervalIntegrable_of_Icc hab.le
  have W (n : ℕ) : 0 ≤ ∫ x in a..b, f x^n :=
    intervalIntegral.integral_nonneg hab.le (fun t ht => pow_nonneg (P t ht) _)
  apply tendsto_order.mpr; constructor
  · intro l hl
    by_cases u : l < 0
    · exact Eventually.of_forall fun n => u.trans_le (Real.rpow_nonneg (W n) _)
    obtain ⟨w,lw,wM⟩ := exists_between hl
    have p := (not_lt.mp u).trans lw.le
    have S : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    obtain ⟨U,o,e,hU⟩ := mem_nhdsWithin.mp (H x hx (Ioi_mem_nhds (wM.trans_eq E.symm)))
    obtain ⟨t,ht⟩ := (mem_closure_iff.mp S) U o e
    obtain ⟨δ,hδ,d⟩ := Metric.mem_nhds_iff.mp ((o.inter isOpen_Ioo).mem_nhds ht)
    let r := t+δ/2
    have tr : t < r := by unfold r; linarith
    have D (s) (hs : s ∈ Icc t r) : s ∈ U ∩ Ioo a b := by
      apply d; rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold r at hs
      constructor <;> linarith [hs.1,hs.2]
    have rb := (D r (right_mem_Icc.mpr tr.le)).2.2
    filter_upwards [(root_volume (sub_pos.mpr tr) p).eventually (lt_mem_nhds lw)] with n hn
    apply hn.trans_le
    apply Real.rpow_le_rpow (by have := sub_pos.mpr tr; positivity) _ (by positivity)
    have J := intervalIntegral.integral_mono_on (μ := volume) tr.le (intervalIntegrable_const (c := w^n))
      (((H.pow n).mono (Icc_subset_Icc ht.2.1.le rb.le)).intervalIntegrable_of_Icc tr.le)
      (fun s hs => pow_le_pow_left₀ p (le_of_lt (hU ⟨(D s hs).1,Ioo_subset_Icc_self (D s hs).2⟩)) n)
    rw [intervalIntegral.integral_const,smul_eq_mul] at J
    exact J.trans (integral_mono_interval ht.2.1.le tr.le rb.le
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs =>
        pow_nonneg (P _ (Ioc_subset_Icc_self hs)) _) (V n))
  intro u hu
  filter_upwards [(root_volume (sub_pos.mpr hab) z).eventually (gt_mem_nhds hu)] with n hn
  apply lt_of_le_of_lt _ hn
  apply Real.rpow_le_rpow (W n) _ (by positivity)
  have D := intervalIntegral.integral_mono_on hab.le (V n) (intervalIntegrable_const (c := M^n))
    (fun t ht => pow_le_pow_left₀ (P t ht) (K.2 ⟨t,ht,rfl⟩) n)
  simpa [smul_eq_mul] using D

-- 380:4-4 exercise ProperPowers | Nonnegative real powers of the modulus, including the constant zeroth power.
theorem exercise_6_2_4_a (h : Proper f a b) {p : ℝ} (hp : 0 ≤ p) :
    Proper (fun x => |f x| ^ p) a b := by
  obtain ⟨C,B⟩ := proposition_6_1_1 h
  exact example_6_1_3 h (show MapsTo f (Icc a b) (Icc (-C) C) from fun _ hx => abs_le.mp (B _ hx))
    (show ContinuousOn (fun x : ℝ => |x| ^ p) _ from
      (continuous_abs.rpow_const fun _ => Or.inr hp).continuousOn)

def scaled (f : ℝ → ℝ) (p : ℝ) (u : Tagged a b) (i : ℕ) := f (u.t i)*dx u.p i ^ (1/p)
def sampleNorm (f : ℝ → ℝ) (p : ℝ) (u : Tagged a b) :=
  (∑ i ∈ Finset.range u.p.n, |scaled f p u i| ^ p) ^ (1/p)
def powerMean (f : ℝ → ℝ) (p a b : ℝ) := (∫ t in a..b, |f t| ^ p) ^ (1/p)

lemma sample_limit (h : Proper f a b) {p : ℝ} (hp : 0 < p) :
    Tendsto (sampleNorm f p) (FineFilter a b) (𝓝 (powerMean f p a b)) := by
  refine ((p354_l23.mp (bridge (exercise_6_2_4_a h hp.le)).2).rpow_const
    (Or.inr (by positivity : 0 ≤ 1/p))).congr' (Eventually.of_forall fun u => ?_)
  unfold sampleNorm definition_6_1_3
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := width_pos u.p (Finset.mem_range.mp hi)
  rw [scaled,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hi' _),Real.mul_rpow (abs_nonneg _)
    (Real.rpow_nonneg hi'.le _),← Real.rpow_mul hi'.le,one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

-- 380:5-28 exercise IntegralHolder | Split each width between conjugate powers and apply finite Hölder before passing to the limit.
theorem exercise_6_2_4_b (h : Proper f a b) (k : Proper g a b) {p q : ℝ}
    (e : Real.HolderConjugate p q) :
    |∫ t in a..b, f t*g t| ≤ powerMean f p a b * powerMean g q a b := by
  haveI := fine_ne h.1
  refine le_of_tendsto_of_tendsto' (p354_l23.mp (bridge (proposition_6_1_4_e h k)).2).abs
    ((sample_limit h e.pos).mul (sample_limit k e.symm.pos)) (fun u => ?_)
  have H := Real.Lr_rpow_le_Lp_mul_Lq (Finset.range u.p.n) (scaled f p u) (scaled g q u) e
  simp only [Real.rpow_one] at H
  apply le_trans _ H
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro i hi
  have r := width_pos u.p (Finset.mem_range.mp hi)
  rw [scaled,scaled,mul_mul_mul_comm,← Real.rpow_add r,e.one_div_add_one_div,div_one,Real.rpow_one]; rfl

-- 380:29-52 exercise IntegralMinkowski | Finite Minkowski with a common width factor, also for exponent one.
theorem exercise_6_2_4_c (h : Proper f a b) (k : Proper g a b) {p : ℝ} (hp : 1 ≤ p) :
    powerMean (f+g) p a b ≤ powerMean f p a b + powerMean g p a b := by
  haveI := fine_ne h.1
  have u := zero_lt_one.trans_le hp
  refine le_of_tendsto_of_tendsto' (sample_limit (proposition_6_1_4_a h k) u)
    ((sample_limit h u).add (sample_limit k u)) fun v => ?_
  simpa [sampleNorm,scaled,add_mul] using
    Real.Lp_add_le (Finset.range v.p.n) (scaled f p v) (scaled g p v) hp

-- 380:87-92 claim CauchyBunyakovskii | Footnote 6 specializes Hölder to the self-conjugate pair.
theorem p380_l87 (h : Proper f a b) (k : Proper g a b) :
    |∫ t in a..b, f t*g t| ≤ powerMean f 2 a b * powerMean g 2 a b :=
  exercise_6_2_4_b h k Real.HolderConjugate.two_two
-- 380:52-53 open exercise_6_2_4_c_reverse | The claimed reverse for 0<p<1 fails by cancellation of constants 1 and −1. A reverse inequality needs additional sign hypotheses.
-- 380:52-53 counterexample ReverseMinkowskiFailure | p=1/2 on [0,1]; two unit quasi-norms but zero sum.
theorem exercise_6_2_4_c_reverse_obstruction :
    let N := fun f : ℝ → ℝ => (∫ x in (0:ℝ)..1, |f x| ^ (1/2:ℝ)) ^ (2:ℕ)
    ∃ f g, Proper f 0 1 ∧ Proper g 0 1 ∧ N (f+g) < N f + N g := by
  refine ⟨fun _ => 1,fun _ => -1,corollary_6_1_1 zero_lt_one continuousOn_const,
    corollary_6_1_1 zero_lt_one continuousOn_const,?_⟩
  norm_num [Real.zero_rpow]

-- 380:54-74 exercise SignedJensen | Normalization cancels orientation for either sign of c.
theorem exercise_6_2_4_d (h : Continuous f) (k : ConvexOn ℝ univ f)
    (u : Continuous g) (hb : b ≠ 0) :
    f (1/b * ∫ x in (0:ℝ)..b, g x) ≤ 1/b * ∫ x in (0:ℝ)..b, f (g x) := by
  have H := k.map_set_average_le (μ := volume) (t := uIoc 0 b) (f := g)
    h.continuousOn isClosed_univ (by simp [Real.volume_uIoc,hb])
    (by simp [Real.volume_uIoc]) (ae_of_all _ fun _ => mem_univ _)
    (intervalIntegrable_iff.mp (u.intervalIntegrable 0 b))
    (intervalIntegrable_iff.mp ((h.comp u).intervalIntegrable 0 b))
  simpa [interval_average_eq,one_div,smul_eq_mul] using H

abbrev PositiveAtOnePoint := @exercise_6_2_1_a
abbrev IntegralPowerMaximum := @exercise_6_2_3
abbrev IntegralHolder := @exercise_6_2_4_b
abbrev IntegralMinkowski := @exercise_6_2_4_c
abbrev CauchyBunyakovskii := @p380_l87
abbrev SignedJensen := @exercise_6_2_4_d
abbrev AbelIndexMismatch := @p375_l25_obstruction
abbrev FrozenLimit := @p377_l72
abbrev BonnetDecreasing := @lemma_6_2_4
abbrev SecondMean := @theorem_6_2_6
abbrev AbelTransformation := @p375_l19
abbrev AbelBounds := @lemma_6_2_2
abbrev ContinuousAccumulation := @lemma_6_2_3
abbrev AccumulationBound := @p376_l25
abbrev RightSampleFailure := @p377_l37_obstruction
abbrev FrozenLeftEstimate := @p377_l37_corrected
abbrev ComplementDirection := @p379_l04_obstruction
abbrev BonnetWeights := @p379_l04_corrected
abbrev ZeroIntegral := @exercise_6_2_1_b
abbrev InteriorBounds := @exercise_6_2_2_a
abbrev InteriorMean := @exercise_6_2_2_b
abbrev ProperPowers := @exercise_6_2_4_a
abbrev ReverseMinkowskiFailure := @exercise_6_2_4_c_reverse_obstruction
end
end Zorich.MathematicalAnalysis1.Chapter06
