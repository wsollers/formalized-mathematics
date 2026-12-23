import Tao.Analysis2.Chapter01.CompleteSpaces

/-! Exercise 1.4.8(a,b,d,e,f) (PDF 32). Construct the quotient of Cauchy
sequences and its distance, then identify the original space inside it. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology Set

variable {X : Type*} {d : X → X → ℝ}

abbrev CauchyStream (d : X → X → ℝ) := {u : ℕ → X // CauchyIn d u}

def formallyEqual (u v : CauchyStream d) : Prop :=
  Tendsto (fun n => d (u.val n) (v.val n)) atTop (𝓝 0)

theorem exercise_1_4_8_a (hd : MetricLaws d) :
    Equivalence (formallyEqual (d := d)) := by
  have he (u v : CauchyStream d) : formallyEqual u v ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, d (u.val n) (v.val n) < ε := by
    unfold formallyEqual
    rw [Metric.tendsto_atTop]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg ..)]
  constructor
  · intro u
    exact (he _ _).mpr fun ε hε => ⟨0, fun n _ => (hd.self _).trans_lt hε⟩
  · intro u v h
    apply (he _ _).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (he _ _).mp h ε hε
    exact ⟨N, fun n hn => (hd.symm _ _).trans_lt (hN n hn)⟩
  · intro u v w huv hvw
    apply (he _ _).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (he _ _).mp huv _ (half_pos hε)
    obtain ⟨M, hM⟩ := (he _ _).mp hvw _ (half_pos hε)
    refine ⟨max N M, fun n hn => ?_⟩
    exact (hd.triangle _ (v.val n) _).trans_lt
      ((add_lt_add (hN n (by omega)) (hM n (by omega))).trans_eq (add_halves ε))

abbrev FormalEqualityEquivalence := @exercise_1_4_8_a

def formalSetoid (hd : MetricLaws d) : Setoid (CauchyStream d) :=
  ⟨formallyEqual, exercise_1_4_8_a hd⟩

abbrev FormalSpace (hd : MetricLaws d) := Quotient (formalSetoid hd)

def formalLimit (hd : MetricLaws d) (u : CauchyStream d) : FormalSpace hd :=
  Quotient.mk'' u

theorem exercise_1_4_8_b_exists (hd : MetricLaws d) (u v : CauchyStream d) :
    ∃ L, Tendsto (fun n => d (u.val n) (v.val n)) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := u.property _ (half_pos hε)
  obtain ⟨M, hM⟩ := v.property _ (half_pos hε)
  refine ⟨max N M, fun j hj k hk => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hN k (by omega) j (by omega), hM j (by omega) k (by omega),
      hd.triangle (u.val k) (u.val j) (v.val k), hd.triangle (u.val j) (v.val j) (v.val k)]
  · linarith [hN j (by omega) k (by omega), hM k (by omega) j (by omega),
      hd.triangle (u.val j) (u.val k) (v.val j), hd.triangle (u.val k) (v.val k) (v.val j)]

abbrev TermwiseDistanceHasLimit := @exercise_1_4_8_b_exists

def limitingDistance (hd : MetricLaws d) (u v : CauchyStream d) : ℝ :=
  (exercise_1_4_8_b_exists hd u v).choose

lemma tendsToLimitingDistance (hd : MetricLaws d) (u v : CauchyStream d) :
    Tendsto (fun n => d (u.val n) (v.val n)) atTop (𝓝 (limitingDistance hd u v)) :=
  (exercise_1_4_8_b_exists hd u v).choose_spec

lemma limitingDistanceNonneg (hd : MetricLaws d) (u v : CauchyStream d) :
    0 ≤ limitingDistance hd u v :=
  ge_of_tendsto (tendsToLimitingDistance hd u v) (Eventually.of_forall fun _ => hd.nonneg ..)

lemma limitingDistanceZero (hd : MetricLaws d) (u v : CauchyStream d) :
    limitingDistance hd u v = 0 ↔ formallyEqual u v := by
  exact ⟨fun h => by unfold formallyEqual; rw [← h]; exact tendsToLimitingDistance hd u v,
    fun h => tendsto_nhds_unique (tendsToLimitingDistance hd u v) h⟩

lemma limitingDistanceSymm (hd : MetricLaws d) (u v : CauchyStream d) :
    limitingDistance hd u v = limitingDistance hd v u := by
  exact tendsto_nhds_unique (tendsToLimitingDistance hd u v)
    ((tendsToLimitingDistance hd v u).congr' (Eventually.of_forall fun _ => hd.symm ..))

lemma limitingDistanceTriangle (hd : MetricLaws d) (u v w : CauchyStream d) :
    limitingDistance hd u w ≤ limitingDistance hd u v + limitingDistance hd v w :=
  le_of_tendsto_of_tendsto (tendsToLimitingDistance hd u w)
    ((tendsToLimitingDistance hd u v).add (tendsToLimitingDistance hd v w))
    (Eventually.of_forall fun _ => hd.triangle ..)

theorem exercise_1_4_8_b_substitution (hd : MetricLaws d) (u v u' v' : CauchyStream d)
    (hu : formallyEqual u u') (hv : formallyEqual v v') :
    limitingDistance hd u v = limitingDistance hd u' v' := by
  have hu0 := (limitingDistanceZero hd _ _).mpr hu
  have hv0 := (limitingDistanceZero hd _ _).mpr hv
  have hu' := limitingDistanceSymm hd u u'
  have hv' := limitingDistanceSymm hd v v'
  apply le_antisymm
  · linarith [limitingDistanceTriangle hd u u' v, limitingDistanceTriangle hd u' v' v]
  · linarith [limitingDistanceTriangle hd u' u v', limitingDistanceTriangle hd u v v']

abbrev LimitingDistanceSubstitution := @exercise_1_4_8_b_substitution

def formalDistance (hd : MetricLaws d) (x y : FormalSpace hd) : ℝ :=
  Quotient.liftOn₂' x y (limitingDistance hd) (exercise_1_4_8_b_substitution hd)

theorem exercise_1_4_8_b (hd : MetricLaws d) : MetricLaws (formalDistance hd) := by
  have hn : ∀ a b, 0 ≤ formalDistance hd a b :=
    fun a b => Quotient.inductionOn₂' a b (limitingDistanceNonneg hd)
  have he : ∀ a b, formalDistance hd a b = 0 ↔ a = b := by
    intro a b
    induction a, b using Quotient.inductionOn₂' with
    | _ u v =>
      exact (limitingDistanceZero hd u v).trans (@Quotient.eq'' _ (formalSetoid hd) u v).symm
  obtain ⟨hs, hp⟩ := (remark_1_1_3 hn).mpr he
  exact ⟨hn, hs, hp, fun a b => Quotient.inductionOn₂' a b (limitingDistanceSymm hd),
    fun a b c => Quotient.inductionOn₃' a b c (limitingDistanceTriangle hd)⟩

abbrev FormalMetric := @exercise_1_4_8_b

def constantPoint (hd : MetricLaws d) (x : X) : FormalSpace hd :=
  formalLimit hd ⟨fun _ => x, fun _ hε => ⟨0, fun _ _ _ _ => (hd.self x).trans_lt hε⟩⟩

theorem exercise_1_4_8_d (hd : MetricLaws d) (x y : X) :
    (x = y ↔ constantPoint hd x = constantPoint hd y) ∧
    d x y = formalDistance hd (constantPoint hd x) (constantPoint hd y) := by
  have he : d x y = formalDistance hd (constantPoint hd x) (constantPoint hd y) := by
    unfold constantPoint formalLimit formalDistance
    rw [Quotient.liftOn₂'_mk'']
    exact tendsto_nhds_unique tendsto_const_nhds (tendsToLimitingDistance hd _ _)
  refine ⟨?_, he⟩
  rw [← hd.zero_iff, ← (exercise_1_4_8_b hd).zero_iff, he]

abbrev ConstantPointEmbedding := @exercise_1_4_8_d

theorem exercise_1_4_8_f (hd : MetricLaws d) (u : CauchyStream d) :
    ConvergesIn (formalDistance hd) 0 (fun n => constantPoint hd (u.val n)) (formalLimit hd u) := by
  intro ε hε
  obtain ⟨N, hN⟩ := u.property ε hε
  refine ⟨N, by omega, fun n hn => ?_⟩
  dsimp only [constantPoint, formalLimit, formalDistance]
  rw [Quotient.liftOn₂'_mk'']
  apply le_of_tendsto (tendsToLimitingDistance hd _ _)
  exact eventually_atTop.mpr ⟨N, fun j hj => (hN n hn j hj).le⟩

abbrev ActualLimitIsFormalLimit := @exercise_1_4_8_f

theorem exercise_1_4_8_e (hd : MetricLaws d) :
    ClosureOf (formalDistance hd) (range (constantPoint hd)) = univ := by
  apply eq_univ_of_forall
  intro x
  induction x using Quotient.inductionOn' with
  | _ u =>
    apply (proposition_1_2_10 (exercise_1_4_8_b hd) _ _).2.mpr
    exact ⟨fun n => constantPoint hd (u.val n), fun n _ => mem_range_self (u.val n),
      remark_1_1_16 (by norm_num : (0 : ℤ) ≤ 1) (exercise_1_4_8_f hd u)⟩

abbrev OriginalSpaceDense := @exercise_1_4_8_e

end
end Tao.Analysis2.Chapter01
