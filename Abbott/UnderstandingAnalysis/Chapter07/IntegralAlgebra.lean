import Abbott.UnderstandingAnalysis.Chapter07.AlmostContinuity
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Algebra and calculus of Riemann integrals. Almost everywhere continuity passes to
combinations and joined intervals, and the values are those of the interval integral.
-/

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

variable {a b c : ℝ} {f g F G : ℝ → ℝ} {n : ℕ} {p : ℕ → ℝ}

/-- Continuous operations preserve integrability. -/
theorem combineIntegrable {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (h : RiemannIntegrable f a b)
    (k : RiemannIntegrable g a b) : RiemannIntegrable (fun x => φ (f x,g x)) a b := by
  have e : a < b := h.choose_spec.1
  obtain ⟨M,hM⟩ := integrableBounded h
  obtain ⟨K,hK⟩ := integrableBounded k
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-M) M ×ˢ Icc (-K) K)).exists_bound_of_continuousOn hφ.continuousOn
  refine (integrableIff e).mpr ⟨⟨C,fun x i => hC _ ⟨abs_le.mp (hM x i),abs_le.mp (hK x i)⟩⟩,?_⟩
  filter_upwards [integrableAlmostContinuous h,integrableAlmostContinuous k] with x u v i
  exact hφ.continuousAt.comp ((u i).prodMk (v i))

theorem productIntegrable (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    RiemannIntegrable (fun x => f x*g x) a b := combineIntegrable continuous_mul h k

theorem linearIntegral (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) (c d : ℝ) :
    RiemannIntegrable (fun x => c*f x+d*g x) a b ∧
      (∫ x in a..b, c*f x+d*g x) = c*(∫ x in a..b, f x)+d*(∫ x in a..b, g x) := by
  refine ⟨combineIntegrable (φ := fun z => c*z.1+d*z.2) (by fun_prop) h k,?_⟩
  rw [intervalIntegral.integral_add ((taggedValue h.choose_spec).1.const_mul c)
    ((taggedValue k.choose_spec).1.const_mul d),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem orderedIntegral (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b)
    (l : ∀ x ∈ Icc a b, f x ≤ g x) : (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  intervalIntegral.integral_mono_on h.choose_spec.1.le (taggedValue h.choose_spec).1
    (taggedValue k.choose_spec).1 l

theorem absoluteValueIntegral (h : RiemannIntegrable f a b) :
    RiemannIntegrable (fun x => |f x|) a b ∧ |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| :=
  ⟨combineIntegrable (φ := fun z => |z.1|) (by fun_prop) h h,
    intervalIntegral.abs_integral_le_integral_abs h.choose_spec.1.le⟩

theorem joinIntegrable (h : RiemannIntegrable f a b) (k : RiemannIntegrable f b c) :
    RiemannIntegrable f a c := by
  have e : a < b := h.choose_spec.1
  have e' : b < c := k.choose_spec.1
  obtain ⟨M,hM⟩ := integrableBounded h
  obtain ⟨K,hK⟩ := integrableBounded k
  refine (integrableIff (e.trans e')).mpr ⟨⟨max M K,fun x i => ?_⟩,?_⟩
  · rcases le_total x b with l|l
    · exact (hM x ⟨i.1,l⟩).trans (le_max_left _ _)
    · exact (hK x ⟨l,i.2⟩).trans (le_max_right _ _)
  · filter_upwards [integrableAlmostContinuous h,integrableAlmostContinuous k,
      (countable_singleton b).ae_notMem volume] with x u v w i
    rcases lt_or_gt_of_ne w with l|l
    · exact u ⟨i.1,l⟩
    · exact v ⟨l,i.2⟩

theorem joinedIntegral (h : RiemannIntegrable f a b) (k : RiemannIntegrable f b c) :
    RiemannIntegrable f a c ∧ (∫ x in a..b, f x)+(∫ x in b..c, f x) = ∫ x in a..c, f x :=
  ⟨joinIntegrable h k,intervalIntegral.integral_add_adjacent_intervals
    (taggedValue h.choose_spec).1 (taggedValue k.choose_spec).1⟩

theorem primitiveDerivative (h : RiemannIntegrable f a b) :
    ContinuousOn (fun x => ∫ z in a..x, f z) (Icc a b) ∧ ∀ x ∈ Icc a b,
      ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (fun y => ∫ z in a..y, f z) (f x) (Icc a b) x := by
  obtain ⟨I,h⟩ := h
  have i := (taggedValue h).1
  have e := h.1.le
  have j := (intervalIntegrable_iff_integrableOn_Icc_of_le e).mp i
  constructor
  · exact uIcc_of_le e ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le e ▸ j)
  · intro x hx c
    haveI : Fact (x ∈ Icc a b) := ⟨hx⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := Icc a b) (i.mono_set ?_) ?_ c
    · rw [uIcc_of_le hx.1,uIcc_of_le e]; exact Icc_subset_Icc_right hx.2
    · exact ⟨Icc a b,self_mem_nhdsWithin,j.aestronglyMeasurable⟩

theorem integralOfDerivative (h : RiemannIntegrable f a b)
    (d : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    HasRiemannIntegral f a b (F b-F a) :=
  (riemannIntegral_iff h).mpr (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    h.choose_spec.1.le (fun x i => (d x i).continuousWithinAt)
    (fun x i => (d x (Ioo_subset_Icc_self i)).hasDerivAt (Icc_mem_nhds i.1 i.2))
    (taggedValue h.choose_spec).1).symm

theorem continuousPiece (r : a < b) (h : ContinuousOn f (Icc a b)) : RiemannIntegrable f a b :=
  ⟨_,continuousIntegral r h⟩

/-- Integrating the derivative of `F*G` gives integration by parts. -/
theorem integrateByParts (d : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x)
    (e : ∀ x ∈ Icc a b, HasDerivWithinAt G (g x) (Icc a b) x)
    (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    ∃ J, HasRiemannIntegral (fun x => f x*G x) a b J ∧
      HasRiemannIntegral (fun x => F x*g x) a b (F b*G b-F a*G a-J) := by
  have r := h.choose_spec.1
  have A := productIntegrable h (continuousPiece r fun x i => (e x i).continuousWithinAt)
  have B := productIntegrable (continuousPiece r fun x i => (d x i).continuousWithinAt) k
  refine ⟨_,(riemannIntegral_iff A).mpr rfl,(riemannIntegral_iff B).mpr ?_⟩
  have S := linearIntegral A B 1 1
  have T := integralOfDerivative S.1 (F := fun x => F x*G x) fun x i =>
    ((d x i).mul (e x i)).congr_deriv (by ring)
  have := (taggedValue T).2.trans S.2
  linarith

/-- Values attained on each cell can be used together as tags. -/
theorem chooseTags (P : ℕ → ℝ → Prop) (h : ∀ i < n, ∃ z ∈ Icc (p i) (p (i+1)), P i z) :
    ∃ t, TagsOn n p t ∧ ∀ i < n, P i (t i) := by
  classical
  refine ⟨fun i => if k : i < n then (h i k).choose else 0,fun i k => ?_,fun i k => ?_⟩ <;>
    simp only [k,dite_true]
  exacts [(h i k).choose_spec.1,(h i k).choose_spec.2]

theorem crudeBounds (h : GloballyBoundedOn f (Icc a b)) (k : IntervalPartition a b n p) :
    sInf (f '' Icc a b)*(b-a) ≤ LowerSum f n p ∧ LowerSum f n p ≤ UpperSum f n p ∧
      UpperSum f n p ≤ sSup (f '' Icc a b)*(b-a) := by
  have B (i) (hi : i ∈ Finset.range n) := cellSubset k (Finset.mem_range.mp hi)
  have N (i) (hi : i ∈ Finset.range n) := (k.2.2.2 i (Finset.mem_range.mp hi)).le
  refine ⟨?_,lowerBelowUpper h k k,?_⟩
  · rw [mul_comm,← partitionLength k,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (le_csInf ((nonempty_Icc.mpr (N i hi)).image f) (forall_mem_image.mpr fun x hx =>
        (valueBounds h Subset.rfl (B i hi hx)).1)) (sub_nonneg.mpr (N i hi))
  · rw [mul_comm,← partitionLength k,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (csSup_le ((nonempty_Icc.mpr (N i hi)).image f) (forall_mem_image.mpr fun x hx =>
        (valueBounds h Subset.rfl (B i hi hx)).2)) (sub_nonneg.mpr (N i hi))

end Abbott.UnderstandingAnalysis.Chapter07
