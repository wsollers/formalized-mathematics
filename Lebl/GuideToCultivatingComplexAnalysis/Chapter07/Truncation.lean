import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Darboux

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Metric MeasureTheory
open scoped Real
open Real (circleAverage)
open scoped Topology Interval
variable {f : ℂ → Value} {U : Set ℂ} {p : ℂ} {r : ℝ}

def floorTrace (f : ℂ → Value) (n : ℕ) (z : ℂ) :=
  max (-(n:ℝ)) (WithBot.unbotD (-(n:ℝ)) (f z))

lemma floorTrace_le {n : ℕ} {z : ℂ} {b : ℝ} :
    floorTrace f n z ≤ b ↔ -(n:ℝ) ≤ b ∧ f z ≤ ↑b := by
  unfold floorTrace
  cases f z using WithBot.recBotCoe <;> simp [max_le_iff]

private lemma traceUSC (h : UpperSemicontinuousOn f U) (n : ℕ) :
    UpperSemicontinuousOn (floorTrace f n) U := by
  intro z hz b l
  have e (x : ℂ) : floorTrace f n x < b ↔ -(n:ℝ) < b ∧ f x < ↑b := by
    unfold floorTrace
    cases f x using WithBot.recBotCoe <;> simp [max_lt_iff]
  obtain ⟨d,j⟩ := (e z).mp l
  exact (h z hz _ j).mono fun x hx => (e x).mpr ⟨d,hx⟩

private lemma lipschitzMajorants {g : ℂ → ℝ} (h : UpperSemicontinuousOn g U)
    (u : U.Nonempty) {M : ℝ} (b : ∀ z ∈ U, g z ≤ M) :
    ∃ G : ℕ → ℂ → ℝ, (∀ n, Continuous (G n)) ∧
      (∀ n, ∀ x ∈ U, g x ≤ G n x ∧ G n x ≤ M) ∧
      ∀ x ∈ U, Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
  let A := fun (n : ℕ) (x : ℂ) => (fun y => g y - n * dist y x) '' U
  let G := fun n x => sSup (A n x)
  have nonempty (n x) : (A n x).Nonempty := u.image _
  have bound (n x) : M ∈ upperBounds (A n x) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (sub_le_self _ (by positivity)).trans (b y hy)
  have L (n : ℕ) (x y : ℂ) (hy : y ∈ U) : g y - n * dist y x ≤ G n x :=
    le_csSup ⟨_,bound n x⟩ (mem_image_of_mem _ hy)
  have B (n x) (hx : x ∈ U) : g x ≤ G n x := by simpa using L n x x hx
  refine ⟨G,fun n => ?_,fun n x hx => ⟨B n x hx,csSup_le (nonempty n x)
    (fun _ ht => bound n x ht)⟩,fun x hx => ?_⟩
  · refine (LipschitzWith.of_le_add_mul' (f := G n) n ?_).continuous
    intro x y
    apply csSup_le (nonempty n x)
    rintro _ ⟨z,hz,rfl⟩
    linarith [L n y z hz,mul_le_mul_of_nonneg_left (dist_triangle z x y) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,d,j⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h x hx (g x+ε/2) (lt_add_of_pos_right _ (half_pos e))))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((M-g x)/δ))] with n hn
  have k : G n x ≤ g x+ε/2 := by
    apply csSup_le (nonempty n x)
    rintro _ ⟨y,hy,rfl⟩
    by_cases t : dist y x < δ
    · exact (sub_le_self _ (by positivity)).trans (j (mem_ball.mpr t) hy).le
    have m := mul_le_mul_of_nonneg_left (le_of_not_gt t) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith [b y hy,(div_le_iff₀ d).mp hn]
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (B n x hx))]
  linarith

lemma floorTraceMean (a : 0 < r) (k : UpperSemicontinuousOn f (sphere p r)) (n : ℕ) :
    CircleIntegrable (floorTrace f n) p r ∧
      UpperMean f p r ≤ ↑(circleAverage (floorTrace f n) p r) := by
  let g := floorTrace f n
  have u : (sphere p r).Nonempty := ⟨_,circleMap_mem_sphere p a.le 0⟩
  have h := traceUSC k n
  obtain ⟨w,_,m⟩ := h.exists_isMaxOn u (isCompact_sphere _ _)
  obtain ⟨G,c,b,l⟩ := lipschitzMajorants h u (M := g w) (fun _ hz => m hz)
  let D := (n:ℝ) + |g w|
  have J (x) : -(n:ℝ) ≤ g x := le_max_left _ _
  have B (i x) (hx : x ∈ sphere p r) : ‖G i x‖ ≤ D := by
    obtain ⟨s,t⟩ := b i x hx
    change g x ≤ G i x at s
    (try dsimp only); rw [Real.norm_eq_abs,abs_le]
    unfold D
    constructor <;> linarith [J x,le_abs_self (g w),abs_nonneg (g w),Nat.cast_nonneg (α := ℝ) n]
  have C (i) := (c i).comp (continuous_circleMap p r)
  have L (t) := l _ (circleMap_mem_sphere p a.le t)
  constructor
  · rw [circleIntegrable_def]
    apply (intervalIntegrable_const (c := D)).mono_fun'
    · exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun i => (C i).aestronglyMeasurable) (Eventually.of_forall L)
    refine Eventually.of_forall fun t => ?_
    (try dsimp only); rw [Real.norm_eq_abs,abs_le]
    have e := circleMap_mem_sphere p a.le t
    change -D ≤ g (circleMap p r t) ∧ g (circleMap p r t) ≤ D
    unfold D
    constructor <;> linarith [J (circleMap p r t),show g (circleMap p r t) ≤ g w from m e,
      le_abs_self (g w),abs_nonneg (g w),Nat.cast_nonneg (α := ℝ) n]
  have T : Tendsto (fun i => circleAverage (G i) p r) atTop (𝓝 (circleAverage g p r)) := by
    simp_rw [Real.circleAverage_def,smul_eq_mul]
    apply Tendsto.const_mul
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => D)
      (Eventually.of_forall fun i => (C i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall fun t _ =>
        B i _ (circleMap_mem_sphere p a.le t)) intervalIntegrable_const
      (Eventually.of_forall fun t _ => L t)
  cases E : UpperMean f p r using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe y =>
    apply WithBot.coe_le_coe.mpr
    apply le_of_tendsto_of_tendsto tendsto_const_nhds T
    refine Eventually.of_forall fun i => WithBot.coe_le_coe.mp (E.ge.trans ?_)
    exact csInf_le (OrderBot.bddBelow _) ⟨G i,(c i).continuousOn,
      fun z hz => (floorTrace_le.mp (b i z hz).1).2,rfl⟩

-- Decreasing truncations define the integral for traces bounded above.
def lebesgueMean (f : ℂ → Value) (p : ℂ) (r : ℝ) :=
  sInf (range fun n => (↑(circleAverage (floorTrace f n) p r) : Value))

lemma lebesgueMean_eq (a : 0 < r) (k : UpperSemicontinuousOn f (sphere p r)) :
    lebesgueMean f p r = UpperMean f p r := by
  refine le_antisymm (le_csInf (majorantExists a k) ?_) (le_csInf (range_nonempty _) ?_)
  · rintro _ ⟨g,c,b,rfl⟩
    obtain ⟨M,m⟩ := (isCompact_sphere p r).bddBelow_image c
    obtain ⟨n,t⟩ := exists_nat_gt (-M)
    have e : circleAverage (floorTrace f n) p r ≤ circleAverage g p r := by
      apply Real.circleAverage_mono (floorTraceMean a k n).1 (c.circleIntegrable a.le)
      intro z hz
      rw [abs_of_pos a] at hz
      exact floorTrace_le.mpr ⟨(show -(n:ℝ) ≤ M by linarith).trans
        (m (mem_image_of_mem _ hz)),b z hz⟩
    exact (csInf_le (OrderBot.bddBelow _) (mem_range_self n)).trans (WithBot.coe_le_coe.mpr e)
  rintro _ ⟨n,rfl⟩
  exact (floorTraceMean a k n).2

theorem theorem_7_4_3_lebesgue (o : IsOpen U) (k : UpperSemicontinuousOn f U) :
    Subharmonic f U ↔ ∀ p ∈ U, ∃ R > 0, ball p R ⊆ U ∧
      ∀ r : ℝ, 0 < r → r < R → f p ≤ lebesgueMean f p r := by
  rw [theorem_7_4_3 o k]
  constructor <;> intro h p hp <;> obtain ⟨R,d,s,m⟩ := h p hp <;>
    refine ⟨R,d,s,fun r a b => ?_⟩ <;>
    simpa only [lebesgueMean_eq a (k.mono (sphere_subset_closedBall.trans
      ((closedBall_subset_ball b).trans s)))] using m r a b
abbrev LebesgueSubmeanCriterion := @theorem_7_4_3_lebesgue

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
