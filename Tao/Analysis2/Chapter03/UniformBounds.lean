import Tao.Analysis2.Chapter03.Shifts
import Tao.Analysis2.Chapter03.GeometricSums
import Tao.Analysis2.Chapter03.MovingArguments

/-! §3.3. Control of bounded functions (PDF 61–62). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology Tao.Analysis1.Chapter07

variable {X Y : Type*} {ρ : Y → Y → ℝ} {F : ℕ → X → Y} {f : X → Y}

def definition_3_3_5 (ρ : Y → Y → ℝ) (f : X → Y) := BoundedIn ρ (range f)
abbrev BoundedRangeIn := @definition_3_3_5

theorem p061_l26_corrected (hρ : MetricLaws ρ) :
    BoundedMapIn ρ f ↔ Nonempty Y ∧ BoundedRangeIn ρ f := by
  constructor
  · rintro ⟨y,R,hR,hb⟩
    refine ⟨⟨y⟩,fun z => ⟨R + ρ y z,add_pos_of_pos_of_nonneg hR (hρ.nonneg ..),?_⟩⟩
    rintro _ ⟨x,rfl⟩
    exact (hρ.triangle _ y z).trans_lt (add_lt_add_left (hb x) _)
  · rintro ⟨⟨y⟩,h⟩
    obtain ⟨R,hR,hb⟩ := h y
    exact ⟨y,R,hR,fun x => hb (mem_range_self x)⟩

abbrev BallCriterionForNonemptyTarget := @p061_l26_corrected

theorem p061_l26_counterexample :
    MetricLaws (discreteDistance (X := Empty)) ∧
    BoundedRangeIn discreteDistance (id : Empty → Empty) ∧
    ¬ BoundedMapIn discreteDistance (id : Empty → Empty) :=
  ⟨example_1_1_11 _,fun y => Empty.elim y,fun ⟨y,_⟩ => Empty.elim y⟩

abbrev EmptyTargetHasNoCenter := p061_l26_counterexample

theorem proposition_3_3_6 (hρ : MetricLaws ρ) (ht : UniformLimitIn ρ F f)
    (hF : ∀ n, 0 < n → BoundedRangeIn ρ (F n)) : BoundedRangeIn ρ f := by
  intro y
  obtain ⟨N,_,hN⟩ := ht 1 zero_lt_one
  obtain ⟨R,hR,hb⟩ := hF (N+1) (by omega) y
  refine ⟨1+R,by positivity,?_⟩
  rintro _ ⟨x,rfl⟩
  have h₁ : ρ (f x) (F (N+1) x) < 1 := by
    rw [hρ.symm]
    exact hN _ (by omega) x
  exact (hρ.triangle _ (F (N+1) x) _).trans_lt (add_lt_add h₁ (hb (mem_range_self x)))

abbrev UniformLimitHasBoundedRange := @proposition_3_3_6

theorem exercise_3_3_6 (hρ : MetricLaws ρ) (ht : UniformLimitIn ρ F f)
    (hF : ∀ n, 0 < n → BoundedMapIn ρ (F n)) : BoundedMapIn ρ f ∧ UniformlyBoundedIn ρ F := by
  have hb := fun n hn => (p061_l26_corrected hρ).mp (hF n hn)
  have hf : BoundedMapIn ρ f := (p061_l26_corrected hρ).mpr
    ⟨(hb 1 (by omega)).1,proposition_3_3_6 hρ ht fun n hn => (hb n hn).2⟩
  exact ⟨hf,exercise_3_2_4 hρ hF ht hf⟩

abbrev LimitBoundThenFamilyBound := @exercise_3_3_6

theorem exercise_3_3_7 :
    (∀ n, BoundedMapIn RealDistance (fun x : openSegment => geometricPartial n x)) ∧
    PointwiseIn RealDistance (fun n (x : openSegment) => geometricPartial n x)
      (fun x => (x : ℝ)/(1-x)) ∧
    ¬ BoundedMapIn RealDistance (fun x : openSegment => (x : ℝ)/(1-x)) := by
  refine ⟨fun n => ⟨0,(n : ℝ)+1,by positivity,fun x => ?_⟩,exercise_3_2_2_c.1,?_⟩
  · have hx : |(x : ℝ)| < 1 := abs_lt.mpr x.property
    change |geometricPartial n x - 0| < (n : ℝ)+1
    rw [sub_zero]
    have hb (k : ℕ) : |geometricPartial k x| ≤ k := by
      unfold geometricPartial
      induction k with
      | zero => simp
      | succ k ih =>
        rw [prefix_succ,Nat.cast_succ]
        apply (abs_add_le ..).trans (add_le_add ih _)
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hx.le
    exact (hb n).trans_lt (by linarith)
  · rintro ⟨y,R,hR,hb⟩
    let A := |y| + R + 1
    have ha : 0 < A := by unfold A; positivity
    have ht : A/(1+A) ∈ openSegment :=
      ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
    have h := hb ⟨_,ht⟩
    change |A/(1+A) / (1-A/(1+A)) - y| < R at h
    have h' : 1 - A/(1+A) = 1/(1+A) := by field_simp; ring
    rw [h',div_div_div_cancel_right₀ (by positivity),div_one] at h
    unfold A at h
    linarith [(abs_lt.mp h).2,le_abs_self y]

abbrev UnboundedPointwiseGeometricLimit := exercise_3_3_7

theorem exercise_3_3_8 {U V : ℕ → X → ℝ} {u v : X → ℝ}
    (hu : UniformLimitIn RealDistance U u) (hv : UniformLimitIn RealDistance V v)
    (h : ∃ M > 0, ∀ n, 0 < n → ∀ x, |U n x| ≤ M ∧ |V n x| ≤ M) :
    UniformLimitIn RealDistance (fun n x => U n x * V n x) (fun x => u x * v x) := by
  obtain ⟨M,hM,hb⟩ := h
  have vb (x : X) : |v x| ≤ M := by
    have hv' := convergenceBridge.mp (exercise_3_2_2_a example_1_1_4 hv x)
    exact le_of_tendsto hv'.abs ((eventually_gt_atTop 0).mono fun n hn => (hb n hn x).2)
  intro ε hε
  have hδ : 0 < ε/(2*M) := by positivity
  obtain ⟨N,hN,hn⟩ := hu _ hδ
  obtain ⟨K,_,hk⟩ := hv _ hδ
  refine ⟨max N K,by omega,fun n h x => ?_⟩
  have h₁ : |V n x - v x| < ε/(2*M) := hk n (by omega) x
  have h₂ : |U n x - u x| < ε/(2*M) := hn n (by omega) x
  change |U n x * V n x - u x * v x| < ε
  rw [show U n x * V n x - u x * v x =
      U n x * (V n x - v x) + (U n x - u x) * v x by ring]
  apply (abs_add_le ..).trans_lt
  rw [abs_mul,abs_mul]
  calc
    _ ≤ M * |V n x - v x| + |U n x - u x| * M :=
      add_le_add (mul_le_mul_of_nonneg_right (hb n (by omega) x).1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (vb x) (abs_nonneg _))
    _ < M * (ε/(2*M)) + ε/(2*M) * M :=
      add_lt_add (mul_lt_mul_of_pos_left h₁ hM) (mul_lt_mul_of_pos_right h₂ hM)
    _ = ε := by field_simp; ring

abbrev UniformProductsWithCommonBound := @exercise_3_3_8

theorem remark_3_3_7 :
    (¬ LimitIn RealDistance RealDistance (Ico 0 1) (fun x => endpointValue x) 1 1) ∧
    (¬ ConvergesIn RealDistance 1 (fun n => segmentPower n (approachingOne n))
      (endpointValue rightEnd)) ∧
    ¬ BoundedMapIn RealDistance (fun x : openSegment => (x : ℝ)/(1-x)) :=
  ⟨example_3_2_5.2.2.2,exercise_3_3_5.2.2.2,exercise_3_3_7.2.2⟩

abbrev PointwiseLimitObstructions := remark_3_3_7

end

end Tao.Analysis2.Chapter03
