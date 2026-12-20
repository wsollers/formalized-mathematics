import Lebl.BasicAnalysis1.Chapter07.CoverExercises

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Filter
open scoped Topology

def spike (n : ℕ) : UnitMaps :=
  ⟨fun t => max 0 (1 - |t.val-recip n|/(recip n-recip (n+1))),by fun_prop⟩

def peak (n : ℕ) : Slab := ⟨recip n, (p280_l12.1 n).1.le,(p280_l12.1 n).2⟩

theorem p286_l12 : (∀ n, dist (spike n) 0 = 1) ∧
    ∀ n m, n ≠ m → dist (spike n) (spike m) = 1 := by
  have bounds (n) (x : Slab) : spike n x ∈ Icc (0:ℝ) 1 := by
    have p := sub_pos.mpr (recipAnti (Nat.lt_succ_self n))
    exact ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) p.le))⟩
  have top (n) : spike n (peak n) = 1 := by simp [spike,peak]
  have sep {n m} (h : n < m) : dist (spike n) (spike m) = 1 := by
    have low : spike n (peak m) = 0 := by
      have p := sub_pos.mpr (recipAnti (Nat.lt_succ_self n))
      apply max_eq_left
      apply sub_nonpos.mpr
      exact (le_div_iff₀ p).mpr (by
        change 1 * _ ≤ |recip m-recip n|
        linarith [neg_le_abs (recip m-recip n),recipAnti.antitone (show n+1 ≤ m from h)])
    apply le_antisymm
    · refine (ContinuousMap.dist_le zero_le_one).mpr fun x => ?_
      rw [Real.dist_eq,abs_le]
      obtain ⟨a,b⟩ := bounds n x
      obtain ⟨c,d⟩ := bounds m x
      constructor <;> linarith
    · simpa [Real.dist_eq,top,low] using
        (ContinuousMap.dist_apply_le_dist (f := spike n) (g := spike m) (peak m))
  constructor
  · intro n
    apply le_antisymm
    · refine (ContinuousMap.dist_le zero_le_one).mpr fun x => ?_
      simpa [Real.dist_eq,abs_of_nonneg (bounds n x).1] using (bounds n x).2
    · simpa [Real.dist_eq,top] using
        (ContinuousMap.dist_apply_le_dist (f := spike n) (g := 0) (peak n))
  · intro n m h
    rcases h.lt_or_gt with i|i
    · exact sep i
    · rw [dist_comm]; exact sep i
abbrev IsolatedUnitPeaks := p286_l12 -- 286:12-14 Continuous clipped tents have norm one and unit pairwise separation.

theorem exercise_7_4_8 : IsClosed (range spike) ∧ ¬IsCompact (range spike) ∧
    IsClosed (closedBall (0 : UnitMaps) 1) ∧ definition_7_1_12 (closedBall (0 : UnitMaps) 1) ∧
    ¬IsCompact (closedBall (0 : UnitMaps) 1) := by
  have bad (x : UnitMaps) (φ : ℕ → ℕ) (m : StrictMono φ) : ¬SeqLim (spike ∘ φ) x := by
    intro h
    obtain ⟨n,t⟩ := Metric.cauchySeq_iff.mp h.cauchySeq 1 zero_lt_one
    exact (t n le_rfl (n+1) (Nat.le_succ n)).ne
      (p286_l12.2 _ _ (m (Nat.lt_succ_self n)).ne)
  have c := isClosed_range_of_not_tendsto bad
  have a : ¬IsCompact (range spike) := by
    intro h
    obtain ⟨x,_,φ,m,t⟩ := h.tendsto_subseq (fun n => mem_range_self n)
    exact bad x φ m t
  refine ⟨c,a,isClosed_closedBall,boundBridge.mpr isBounded_closedBall,fun h =>
    a (h.of_isClosed_subset c ?_)⟩
  rintro _ ⟨n,rfl⟩; exact (p286_l12.1 n).le
abbrev NoncompactUniformUnitBall := exercise_7_4_8 -- 286:8-15 The closed bounded unit ball contains a closed noncompact sequence range.

theorem p282_l03 {a b : ℝ} (h : a < b) :
    CompleteSpace (Segment a b) ∧ IsClosed (closedBall (0 : Segment a b) 1) ∧
    definition_7_1_12 (closedBall (0 : Segment a b) 1) ∧
    ¬IsCompact (closedBall (0 : Segment a b) 1) := by
  refine ⟨proposition_7_4_5 a b,isClosed_closedBall,boundBridge.mpr isBounded_closedBall,fun c => ?_⟩
  have p := sub_pos.mpr h
  let forward : C(Slab,Icc a b) :=
    ⟨fun t => ⟨a+(b-a)*t.val,by
      constructor <;> nlinarith [t.property.1,t.property.2]⟩,by fun_prop⟩
  let back : C(Icc a b,Slab) :=
    ⟨fun t => ⟨(t.val-a)/(b-a),div_nonneg (sub_nonneg.mpr t.property.1) p.le,
      (div_le_one p).mpr (sub_le_sub_right t.property.2 _)⟩,by fun_prop⟩
  have left (t : Slab) : back (forward t) = t := by
    apply Subtype.ext
    change (a+(b-a)*t.val-a)/(b-a) = t.val
    rw [div_eq_iff p.ne']; ring
  let R : Segment a b → UnitMaps := fun f => f.comp forward
  have cont : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Segment a b × Slab => z.1 (forward z.2))
    fun_prop
  apply exercise_7_4_8.2.2.2.2
  apply (c.image cont).of_isClosed_subset isClosed_closedBall
  intro f hf
  refine ⟨f.comp back,?_,?_⟩
  · exact (ContinuousMap.dist_le zero_le_one).mpr fun t =>
      (ContinuousMap.dist_le zero_le_one).mp (show dist f 0 ≤ 1 from hf) (back t)
  · ext t; exact congrArg f (left t)
abbrev NoncompactUniformBallOnAnyInterval := @p282_l03 -- 282:3-8 Rescaling transfers failure of unit-ball compactness to every nondegenerate closed segment.

def quad (a b c : ℝ) : UnitMaps := ⟨fun t => a+b*t.val+c*t.val^2,by fun_prop⟩

theorem exercise_7_4_11 : IsCompact {f : UnitMaps |
    (∃ a b c, f = quad a b c) ∧ ∀ t, |f t| ≤ 1} := by
  let A : Set UnitMaps := {quad 1 0 0, quad 0 1 0, quad 0 0 1}
  let V := Submodule.span ℝ A
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp [A])
  have eq (f : UnitMaps) : f ∈ V ↔ ∃ a b c, f = quad a b c := by
    constructor
    · intro h
      induction h using Submodule.span_induction with
      | mem f h =>
        simp only [A,mem_insert_iff,mem_singleton_iff] at h
        rcases h with rfl|rfl|rfl <;> exact ⟨_,_,_,rfl⟩
      | zero => exact ⟨0,0,0,by ext; simp [quad]⟩
      | add f g _ _ hf hg =>
        obtain ⟨a,b,c,rfl⟩ := hf
        obtain ⟨u,v,w,rfl⟩ := hg
        exact ⟨a+u,b+v,c+w,by ext; simp [quad]; ring⟩
      | smul r f _ hf =>
        obtain ⟨a,b,c,rfl⟩ := hf
        exact ⟨r*a,r*b,r*c,by ext; simp [quad]; ring⟩
    · rintro ⟨a,b,c,rfl⟩
      have k : quad a b c = a • quad 1 0 0 + b • quad 0 1 0 + c • quad 0 0 1 := by
        ext; simp [quad]
      rw [k]
      apply V.add_mem
      · apply V.add_mem <;> apply V.smul_mem <;> apply Submodule.subset_span <;> simp [A]
      · apply V.smul_mem; apply Submodule.subset_span; simp [A]
  convert (isCompact_closedBall (0 : V) 1).image (continuous_subtype_val : Continuous (Subtype.val : V → UnitMaps)) using 1
  ext f
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨f,(eq f).mpr h⟩,?_,rfl⟩
    change dist f 0 ≤ 1
    exact (ContinuousMap.dist_le zero_le_one).mpr fun t => by simpa [Real.dist_eq] using k t
  · rintro ⟨g,h,rfl⟩
    exact ⟨(eq _).mp g.property,fun t => by simpa [Real.dist_eq] using
      (ContinuousMap.dist_le zero_le_one).mp (show dist g.val 0 ≤ 1 from h) t⟩
abbrev QuadraticsInTheUnitBall := exercise_7_4_11 -- 286:20-28 The coefficient family is a finite-dimensional span; include degrees below two.

def chartDist (x y : ℝ) := |chart x-chart y|
theorem exercise_7_4_19_a : definition_7_1_1 chartDist :=
  pull example_7_1_2 (f := chart)
    (Function.LeftInverse.injective (show Function.LeftInverse unchart chart from fun x => (chartProps x).2))
abbrev BoundedChartMetric := exercise_7_4_19_a -- 286:50-64 The signed compression gives a metric on the whole real carrier.

theorem exercise_7_4_19_b (s : Set ℝ) : IsOpen s ↔ Opens chartDist s := by
  rw [Metric.isOpen_iff]
  constructor <;> intro h x hx <;> obtain ⟨r,p,k⟩ := h x hx
  · have c : ContinuousAt unchart (chart x) :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id.abs) (sub_pos.mpr (chartProps x).1).ne'
    obtain ⟨δ,q,m⟩ := Metric.continuousAt_iff.mp c r p
    exact ⟨δ,q,fun y hy => k (by
      have := m (show dist (chart y) (chart x) < δ by simpa [Real.dist_eq,chartDist] using hy)
      rwa [(chartProps y).2,(chartProps x).2] at this)⟩
  · have c : ContinuousAt chart x :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id.abs) (by change 1+|x| ≠ 0; positivity)
    obtain ⟨δ,q,m⟩ := Metric.continuousAt_iff.mp c r p
    exact ⟨δ,q,fun y hy => k y (by simpa [chartDist,Real.dist_eq] using m (show dist y x < δ from hy))⟩
abbrev SameOpenSetsAfterChart := exercise_7_4_19_b -- 286:65-65 Apply the chart and its local inverse to compare open sets.

theorem exercise_7_4_19_c (s : Set ℝ) : IsCompact s ↔ CompactBy chartDist s := by
  rw [isCompact_iff_finite_subcover]
  simp only [CompactBy,exercise_7_4_19_b]
abbrev SameCompactSetsAfterChart := exercise_7_4_19_c -- 286:66-66 The two metrics have identical open covers.

theorem exercise_7_4_19_d (u : ℕ → ℝ) (x : ℝ) : LimBy chartDist u x ↔ SeqLim u x :=
  exercise_7_3_10_c u x
abbrev SameLimitsAfterChart := exercise_7_4_19_d -- 286:67-67 Both metrics have the same real sequential limits.

theorem exercise_7_4_19_e :
    CauchyBy chartDist (Nat.cast : ℕ → ℝ) ∧ ¬CauchySeq (Nat.cast : ℕ → ℝ) := by
  have a := tendsto_natCast_atTop_atTop (R := ℝ)
  have b : SeqLim (chart ∘ (Nat.cast : ℕ → ℝ)) 1 :=
    chartLimit.mp (exercise_7_3_10_b _ (fun M => eventually_atTop.mp (a.eventually (eventually_ge_atTop M))))
  constructor
  · simpa [CauchyBy,chartDist,Real.dist_eq] using definition_7_4_1.mp b.cauchySeq
  · intro h
    obtain ⟨x,k⟩ := cauchySeq_tendsto_of_complete h
    obtain ⟨n,i,j⟩ := ((a.eventually (eventually_gt_atTop (x+1))).and
      (k.eventually (gt_mem_nhds (lt_add_one x)))).exists
    exact i.not_ge j.le
abbrev EscapeBecomesCauchy := exercise_7_4_19_e -- 286:68-68 Integers approach the missing chart endpoint but are not ordinarily Cauchy.

theorem exercise_7_4_19_f : CompleteSpace ℝ ∧
    ¬∀ u, CauchyBy chartDist u → ∃ x, LimBy chartDist u x := by
  refine ⟨inferInstance,fun h => ?_⟩
  obtain ⟨x,k⟩ := h _ exercise_7_4_19_e.1
  exact exercise_7_4_19_e.2 ((exercise_7_4_19_d _ _).mp k).cauchySeq
abbrev IncompleteEquivalentLineMetric := exercise_7_4_19_f -- 286:69-69 The chart metric loses completeness despite preserving convergence.

theorem remark_7_4_16 {X : Type*} [MetricSpace X] {d : X → X → ℝ}
    (m : definition_7_1_1 d) (h : ∀ s, IsOpen s ↔ Opens d s) :
    (∀ s, IsCompact s ↔ CompactBy d s) ∧ (∀ u p, SeqLim u p ↔ LimBy d u p) ∧
    (∃ u, CauchyBy chartDist u ∧ ¬CauchySeq u) ∧
    (CompleteSpace ℝ ∧ ¬∀ u, CauchyBy chartDist u → ∃ x, LimBy chartDist u x) := by
  refine ⟨fun s => by simp only [isCompact_iff_finite_subcover,CompactBy,h],fun u p => ?_,
    ⟨_,exercise_7_4_19_e⟩,exercise_7_4_19_f⟩
  rw [proposition_7_3_11]
  constructor
  · intro k ε i
    have o : Opens d {x | d x p < ε} := by
      intro x hx
      exact ⟨_,sub_pos.mpr hx,fun y hy => (m.triangle y x p).trans_lt (by linarith)⟩
    exact k _ ⟨(h _).mpr o,by simpa [(m.zero p p).mpr rfl] using i⟩
  · intro k V i
    obtain ⟨r,t,b⟩ := (h V).mp i.1 p i.2
    obtain ⟨N,a⟩ := k r t
    exact ⟨N,fun n l => b _ (a n l)⟩
abbrev WhatTheTopologyDetermines := @remark_7_4_16 -- 285:32-36 Open sets determine compactness and limits, but not Cauchy sequences or completeness.

end Lebl.BasicAnalysis1.Chapter07
