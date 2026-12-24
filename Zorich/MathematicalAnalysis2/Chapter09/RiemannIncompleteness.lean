import Zorich.MathematicalAnalysis2.Chapter09.CantorIntervals

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology MeasureTheory
open Zorich.MathematicalAnalysis1.Chapter06

namespace CantorInterval

variable (I : CantorInterval)

-- PDF 41:10–13. Each approximant is a step function. The only
-- possible discontinuities are among the finitely many endpoints.
lemma finiteFrontier (n : ℕ) : (frontier (I.stage n)).Finite := by
  induction n generalizing I with
  | zero =>
    rw [stage,segment,frontier_Icc I.ordered.le]
    exact (Set.finite_singleton _).insert _
  | succ n ih =>
    exact ((ih I.left).union (ih I.right)).subset
      ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))

def characteristic (s : Set ℝ) : ℝ → ℝ := s.indicator 1

lemma proper (n : ℕ) : Proper (characteristic (I.stage n)) I.a I.b := by
  apply (theorem_6_1 I.ordered).mpr
  constructor
  · refine ⟨1,fun x _ => ?_⟩
    by_cases inside : x ∈ I.stage n <;> simp [characteristic,inside]
  filter_upwards [compl_mem_ae_iff.mpr ((I.finiteFrontier n).countable.measure_zero volume)]
    with x regular
  intro _
  exact (continuousOn_const.continuousAt_indicator regular).continuousWithinAt

def functions (n : ℕ) : RiemannClasses I.a I.b :=
  Quotient.mk (p021_l19 I.a I.b) ⟨_,I.proper n⟩

def error (f g : ℝ → ℝ) : ℝ := ∫ x in I.segment, |f x - g x|

lemma representativeDistance (n : ℕ) (g : RiemannRepresentative I.a I.b) :
    p021_l21 I.a I.b 1 (I.functions n) (Quotient.mk (p021_l19 I.a I.b) g) =
      I.error (characteristic (I.stage n)) g.val := by
  change p020_l40 I.a I.b 1 (characteristic (I.stage n)) g.val = _
  rw [(p021_l06 _ _ _ _).1,intervalIntegral.integral_of_le I.ordered.le,
    ← integral_Icc_eq_integral_Ioc]
  rfl

-- For nested sets the absolute difference is the characteristic
-- function of the part removed between the two stages.
lemma errorOfNested {S T : Set ℝ} (inside : S ⊆ I.segment) (nested : T ⊆ S)
    (first : MeasurableSet S) (second : MeasurableSet T) :
    I.error (characteristic S) (characteristic T) = volume.real S - volume.real T := by
  have equal : (fun x => |characteristic S x - characteristic T x|) =
      characteristic (S \ T) := by
    funext x
    by_cases ht : x ∈ T
    · simp [characteristic,ht,nested ht]
    by_cases hs : x ∈ S <;> simp [characteristic,hs,ht]
  have finite := measure_ne_top_of_subset (μ := volume) inside isCompact_Icc.measure_lt_top.ne
  unfold error
  rw [equal,characteristic,integral_indicator_one (first.diff second),
    measureReal_restrict_apply (first.diff second),
    inter_eq_self_of_subset_left (sdiff_subset.trans inside),measureReal_sdiff nested second finite]

theorem cauchy : ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N,
    p021_l21 I.a I.b 1 (I.functions m) (I.functions n) < ε := by
  intro ε positive
  obtain ⟨N,small⟩ := (definition_9_5_1 _).mp I.lengthLimit.cauchySeq ε positive
  have ordered (m n : ℕ) (hm : N < m) (hn : N < n) (le : m ≤ n) :
      p021_l21 I.a I.b 1 (I.functions m) (I.functions n) < ε := by
    refine (I.representativeDistance m ⟨_,I.proper n⟩).trans_lt ?_
    change I.error (characteristic (I.stage m)) (characteristic (I.stage n)) < ε
    rw [I.errorOfNested (I.inside m) (I.nested le) (I.stageClosed m).measurableSet
      (I.stageClosed n).measurableSet]
    have estimate := small m hm n hn
    rw [Real.dist_eq] at estimate
    exact (le_abs_self _).trans_lt estimate
  refine ⟨N,fun m hm n hn => ?_⟩
  rcases le_total m n with forward | backward
  · exact ordered m n hm hn forward
  rw [(example_9_1_9 I.a I.b (p := 1) le_rfl).symmetry]
  exact ordered n m hn hm backward

lemma convergesInMean :
    Tendsto (fun n => I.error (characteristic (I.stage n)) (characteristic I.remaining))
      atTop (𝓝 0) := by
  have tends := I.lengthLimit.sub_const (volume.real I.remaining)
  rw [sub_self] at tends
  exact tends.congr fun n => (I.errorOfNested (I.inside n) (iInter_subset _ n)
    (I.stageClosed n).measurableSet I.closed.measurableSet).symm

lemma stageIntegrable (n : ℕ) :
    Integrable (characteristic (I.stage n)) (volume.restrict I.segment) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le I.ordered.le).mp (bridge (I.proper n)).1

-- PDF 41:13–16. The triangle inequality transfers convergence of
-- representatives to zero integral error with the limiting indicator.
lemma forcedLimit (g : RiemannRepresentative I.a I.b)
    (limit : Tendsto (fun n => p021_l21 I.a I.b 1 (I.functions n)
      (Quotient.mk (p021_l19 I.a I.b) g)) atTop (𝓝 0)) :
    g.val =ᵐ[volume.restrict I.segment] characteristic I.remaining := by
  simp_rw [I.representativeDistance] at limit
  have left : Integrable g.val (volume.restrict I.segment) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le I.ordered.le).mp (bridge g.property).1
  have right : Integrable (characteristic I.remaining) (volume.restrict I.segment) :=
    ((integrable_indicator_iff I.closed.measurableSet).mpr
      (integrableOn_const I.finiteLimit)).restrict
  have small := limit.add I.convergesInMean
  rw [add_zero] at small
  have zero : I.error g.val (characteristic I.remaining) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => abs_nonneg _)
    apply ge_of_tendsto small
    filter_upwards with n
    have middle := I.stageIntegrable n
    unfold error
    refine le_trans ?_ (integral_add (middle.sub left).abs (middle.sub right).abs).le
    refine integral_mono (left.sub right).abs ((middle.sub left).abs.add (middle.sub right).abs) ?_
    intro t
    simp only [Pi.sub_apply]
    rw [abs_sub_comm (characteristic (I.stage n) t) (g.val t)]
    exact abs_sub_le _ _ _
  have equal := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => abs_nonneg _)) (left.sub right).abs).mp zero
  filter_upwards [equal] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

-- Both parts have positive measure arbitrarily close to any point
-- of K. Thus a null modification cannot supply continuity even there.
theorem discontinuous {g : ℝ → ℝ}
    (same : g =ᵐ[volume.restrict I.segment] characteristic I.remaining)
    (x : ℝ) (member : x ∈ I.remaining) : ¬ ContinuousWithinAt g I.segment x := by
  intro continuous
  obtain ⟨r,positive,near⟩ := Metric.continuousWithinAt_iff.mp continuous
    (1/2) (by norm_num)
  obtain ⟨remaining,removed⟩ := I.bothParts member positive
  obtain ⟨y,hy,fy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae remaining.ne'
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans I.contained) same)
  obtain ⟨z,hz,fz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae removed.ne'
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans sdiff_subset) same)
  have high := near (I.contained hy.1) hy.2
  have low := near hz.1.1 hz.2
  simp only [fy,fz,Real.dist_eq,characteristic,indicator_of_mem hy.1,
    indicator_of_notMem hz.1.2,Pi.one_apply,abs_lt] at high low
  linarith

theorem noLimit (f : RiemannClasses I.a I.b) :
    ¬ Tendsto (fun n => p021_l21 I.a I.b 1 (I.functions n) f) atTop (𝓝 0) := by
  refine Quotient.inductionOn f ?_
  intro g limit
  have same := I.forcedLimit g limit
  have regular := ((theorem_6_1 I.ordered).mp g.property).2
  obtain ⟨x,member,good,different⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    I.positiveRemaining.ne' (ae_restrict_of_ae (regular.and (Measure.ae_ne volume I.a)))
  have onInterval := I.contained member
  exact I.discontinuous same x member (good ⟨lt_of_le_of_ne onInterval.1 different.symm,
    onInterval.2⟩)

end CantorInterval

-- PDF 40:23–26 and footnote 5. Use the quotient by equality almost
-- everywhere from §9.1 Example 9. The construction scales to [a,b].
theorem example_9_5_6 {a b : ℝ} (ab : a < b) :
    ¬ CompleteForDistance (example_9_1_9 a b (p := 1) le_rfl) := by
  let I : CantorInterval := ⟨a,b,(b-a)/6,by positivity,by linarith⟩
  exact incompleteOfSequence (example_9_1_9 a b (p := 1) le_rfl)
    I.functions I.cauchy I.noLimit

abbrev p041_l10 := CantorInterval.functions
abbrev FiniteStageIndicators := p041_l10
abbrev p041_l12 := CantorInterval.cauchy
abbrev CauchyInIntegralDistance := p041_l12
abbrev p041_l14 := CantorInterval.forcedLimit
abbrev LimitAgreesWithIndicator := p041_l14
abbrev p041_l16 := @CantorInterval.discontinuous
abbrev DiscontinuousAtEverySurvivingPoint := @p041_l16
abbrev p041_l17 := CantorInterval.noLimit
abbrev NoRiemannLimit := p041_l17
abbrev IncompleteRiemannClasses := @example_9_5_6

end
end Zorich.MathematicalAnalysis2.Chapter09
