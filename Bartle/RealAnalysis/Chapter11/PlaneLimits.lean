import Bartle.RealAnalysis.Chapter11.Metrics

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter03
open scoped Classical

theorem p341_l53 (p q : Plane) : chess p q ≤ euclid p q ∧ euclid p q ≤ taxi p q := by
  unfold chess euclid taxi
  refine ⟨max_le ?_ ?_,?_⟩
  · rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs (p.1-q.1), sq_abs (p.2-q.2),
      mul_nonneg (abs_nonneg (p.1-q.1)) (abs_nonneg (p.2-q.2))]

lemma planeTest {d : Plane → Plane → ℝ} (h : MetricLaws d)
    (b : ∀ p q, chess p q ≤ d p q ∧ d p q ≤ taxi p q) (P : ℕ → Plane) (p : Plane) :
    ConvergesIn d P p ↔ Lim (fun n => (P n).1) p.1 ∧ Lim (fun n => (P n).2) p.2 := by
  rw [p341_l43 h,definition_3_1_3,definition_3_1_3,definition_3_1_3]
  simp only [sub_zero,abs_of_nonneg (h.nonneg _ _)]
  constructor
  · intro t
    constructor <;> intro e he <;> obtain ⟨K,l,r⟩ := t e he <;> refine ⟨K,l,fun n hn => ?_⟩
    · exact ((le_max_left _ _).trans (b (P n) p).1).trans_lt (r n hn)
    · exact ((le_max_right _ _).trans (b (P n) p).1).trans_lt (r n hn)
  · rintro ⟨t,u⟩ e he
    obtain ⟨K,l,r⟩ := t _ (half_pos he)
    obtain ⟨L,_,s⟩ := u _ (half_pos he)
    refine ⟨max K L,by omega,fun n hn => (b (P n) p).2.trans_lt ?_⟩
    unfold taxi; linarith [r n (by omega),s n (by omega)]

theorem example_11_4_5_a (P : ℕ → Plane) (p : Plane) :
    ConvergesIn euclid P p ↔ Lim (fun n => (P n).1) p.1 ∧ Lim (fun n => (P n).2) p.2 :=
  planeTest example_11_4_2_b p341_l53 P p

theorem exercise_11_4_1 : MetricLaws taxi ∧ MetricLaws chess := example_11_4_2_c
theorem exercise_11_4_3 (S : Type*) : MetricLaws (discrete : S → S → ℝ) := example_11_4_2_f

theorem exercise_11_4_4 (P : ℕ → Plane) (p : Plane) :
    ConvergesIn chess P p ↔ Lim (fun n => (P n).1) p.1 ∧ Lim (fun n => (P n).2) p.2 :=
  planeTest exercise_11_4_1.2 (fun x y => ⟨le_rfl,(p341_l53 x y).1.trans (p341_l53 x y).2⟩) P p

theorem exercise_11_4_5 (P : ℕ → Plane) (p : Plane) :
    ConvergesIn taxi P p ↔ Lim (fun n => (P n).1) p.1 ∧ Lim (fun n => (P n).2) p.2 :=
  planeTest exercise_11_4_1.1 (fun x y => ⟨(p341_l53 x y).1.trans (p341_l53 x y).2,le_rfl⟩) P p

theorem exercise_11_4_6 {S : Type*} (u : ℕ → S) (x : S) :
    ConvergesIn discrete u x ↔ ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, u n = x := by
  rw [p341_l43 example_11_4_2_f,definition_3_1_3]
  constructor
  · intro h
    obtain ⟨K,l,m⟩ := h 1 one_pos
    refine ⟨K,l,fun n hn => Classical.byContradiction fun a => ?_⟩
    simpa [discrete,a] using m n hn
  · rintro ⟨K,l,m⟩ e he
    exact ⟨K,l,fun n hn => by simpa [discrete,m n hn] using he⟩

-- The four bounding lines of the diamond, then the axis-aligned square.
theorem exercise_11_4_8_a : {p : Plane | taxi (0,0) p ≤ 1} =
    {p | p.1+p.2 ∈ Icc (-1:ℝ) 1 ∧ p.1-p.2 ∈ Icc (-1:ℝ) 1} := by
  ext p
  simp only [mem_setOf_eq,taxi,zero_sub,abs_neg,mem_Icc]
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]; split_ifs <;> grind

theorem exercise_11_4_8_b : {p : Plane | chess (0,0) p ≤ 1} =
    Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
  ext p; simp [chess,max_le_iff,abs_le, Prod.le_def] <;> tauto

-- Starting at a member, stop at the first grid point which is an upper bound.
lemma grid {A : Set ℝ} (ne : A.Nonempty) (bd : BddAbove A) {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ upperBounds A, ∀ v ∈ upperBounds A, u ≤ v+r := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨w,hw⟩ := bd
  have h : ∃ n : ℕ, x + n*r ∈ upperBounds A := by
    obtain ⟨n,t⟩ := exists_nat_gt ((w-x)/r)
    exact ⟨n,fun y hy => (hw hy).trans (by linarith [(div_lt_iff₀ hr).mp t])⟩
  refine ⟨_,Nat.find_spec h,fun v hv => ?_⟩
  cases e : Nat.find h with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero]; linarith [hv hx]
  | succ k =>
    have a := Nat.find_min h (show k < Nat.find h by omega)
    have b : x + k*r < v := lt_of_not_ge fun p => a (fun y hy => (hv hy).trans p)
    push_cast; linarith

theorem p342_l30 (hc : CompleteIn (dist : ℝ → ℝ → ℝ)) {A : Set ℝ}
    (ne : A.Nonempty) (bd : BddAbove A) : ∃ x, IsLUB A x := by
  choose u hu near using fun n => grid ne bd (invPos n)
  have c : CauchyIn dist u := by
    intro e p
    obtain ⟨N,q⟩ := invSmall p
    refine ⟨N+1,by omega,fun n i m j => ?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [near n _ (hu m),near m _ (hu n),
      invAnti (show N ≤ n by omega),invAnti (show N ≤ m by omega)]
  obtain ⟨x,k⟩ := hc _ c
  have t := convergenceBridge.mp k
  refine ⟨x,fun y hy => ge_of_tendsto t (Eventually.of_forall fun n => hu n hy),?_⟩
  intro v hv
  have z : Lim invIdx 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using le_of_tendsto_of_tendsto t (tendsto_const_nhds.add z)
    (Eventually.of_forall fun n => near n v hv)

theorem p342_l39 {u : ℕ → ℚ} (h : Lim (fun n => (u n:ℝ)) (Real.sqrt 2)) :
    CauchyIn dist u ∧ ¬ ∃ q, ConvergesIn dist u q := by
  refine ⟨cauchyBridge.mpr ?_,?_⟩
  · simpa only [Metric.cauchySeq_iff,Rat.dist_eq,Real.dist_eq] using h.cauchySeq
  rintro ⟨q,k⟩
  have t : Lim (fun n => (u n:ℝ)) q := by
    simpa only [Lim,Metric.tendsto_atTop,Rat.dist_eq,Real.dist_eq] using convergenceBridge.mp k
  exact irrational_sqrt_two ⟨q,tendsto_nhds_unique t h⟩

theorem example_11_4_8_a : ¬ CompleteIn (dist : ℚ → ℚ → ℝ) := by
  choose u l r using fun n => exists_rat_btwn (lt_add_of_pos_right (Real.sqrt 2) (invPos n))
  have t : Lim (fun n => (u n:ℝ)) (Real.sqrt 2) := by
    apply definition_3_1_3.mpr
    intro e p
    obtain ⟨N,q⟩ := invSmall p
    refine ⟨N+1,by omega,fun n i => abs_lt.mpr ?_⟩
    constructor <;> linarith [l n,r n,invAnti (show N ≤ n by omega)]
  exact fun c => (p342_l39 t).2 (c u (p342_l39 t).1)

abbrev PlaneDistanceSandwich := @p341_l53
abbrev EuclideanCoordinateLimits := @example_11_4_5_a
abbrev VerifyPlaneMetrics := @exercise_11_4_1
abbrev VerifyDiscreteMetric := @exercise_11_4_3
abbrev MaximumCoordinateLimits := @exercise_11_4_4
abbrev SumCoordinateLimits := @exercise_11_4_5
abbrev DiscreteEventuallyConstant := @exercise_11_4_6
abbrev TaxicabUnitDiamond := @exercise_11_4_8_a
abbrev MaximumUnitSquare := @exercise_11_4_8_b
abbrev SupremumFromCauchy := @p342_l30
abbrev RationalApproachToRootTwo := @p342_l39
abbrev RationalIncompleteness := @example_11_4_8_a

end
end Bartle.RealAnalysis.Chapter11
