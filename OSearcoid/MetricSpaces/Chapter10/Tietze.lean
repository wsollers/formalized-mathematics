import OSearcoid.MetricSpaces.Chapter08.Separation
import OSearcoid.MetricSpaces.Chapter10.Functions
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Metric Bornology Chapter07 Chapter08 Filter
open scoped Topology
variable {X : Type*} [MetricSpace X] {S : Set X} {a b : ℝ} {f : S → ℝ}

def lowerBand (f : S → ℝ) (a b : ℝ) := Subtype.val '' (f ⁻¹' Iic (a + (b-a)/3))
def upperBand (f : S → ℝ) (a b : ℝ) := Subtype.val '' (f ⁻¹' Ici (b - (b-a)/3))

theorem p193_l40 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b) :
    IsClosed (lowerBand f a b) ∧ IsClosed (upperBand f a b) ∧
    (lowerBand f a b).Nonempty ∧ (upperBand f a b).Nonempty ∧
    Disjoint (lowerBand f a b) (upperBand f a b) := by
  obtain ⟨_,⟨x,rfl⟩,_,low⟩ := lower.exists_between (show a < a+(b-a)/3 by linarith)
  obtain ⟨_,⟨y,rfl⟩,high,_⟩ := upper.exists_between (show b-(b-a)/3 < b by linarith)
  refine ⟨closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Iic.preimage continuous),
    closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Ici.preimage continuous),
    ⟨x.val,x,low.le,rfl⟩,⟨y.val,y,high.le,rfl⟩,disjoint_left.mpr ?_⟩
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,equal⟩
  have same : v = u := Subtype.ext equal
  change f u ≤ a + (b-a)/3 at hu
  change b - (b-a)/3 ≤ f v at hv
  rw [same] at hv
  linarith
abbrev OuterThirdBandsAreNonemptyClosedAndDisjoint := @p193_l40

def p193_l34 (f : S → ℝ) (a b : ℝ) (x : X) :=
  a + (b-a)/3 + (b-a)/3 * separator (upperBand f a b) (lowerBand f a b) x
abbrev DistanceWeightedMiddleThirdCorrection := @p193_l34

theorem p194_l08 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b) :
    Continuous (p193_l34 f a b) ∧
    (∀ x, p193_l34 f a b x ∈ Icc (a+(b-a)/3) (b-(b-a)/3)) ∧
    (∀ x ∈ lowerBand f a b, p193_l34 f a b x = a+(b-a)/3) ∧
    (∀ x ∈ upperBand f a b, p193_l34 f a b x = b-(b-a)/3) := by
  obtain ⟨left,right,low,high,apart⟩ := p193_l40 closed continuous lower upper order
  have values := p152_l20 right left high low apart.symm
  unfold p193_l34
  refine ⟨continuous_const.add (continuous_const.mul
    (example_8_3_12 right left high low apart.symm)), fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have unit : separator (upperBand f a b) (lowerBand f a b) x ∈ Icc (0 : ℝ) 1 := by
      by_cases highX : x ∈ upperBand f a b
      · rw [(values x).1 highX]; exact right_mem_Icc.mpr zero_le_one
      by_cases lowX : x ∈ lowerBand f a b
      · rw [(values x).2.1 lowX]; exact left_mem_Icc.mpr zero_le_one
      exact Ioo_subset_Icc_self ((values x).2.2 highX lowX)
    constructor <;> nlinarith [unit.1,unit.2]
  · rw [(values x).2.1 hx]; ring
  rw [(values x).1 hx]; ring
abbrev MiddleThirdCorrectionHitsTheEndpointsOnTheOuterBands := @p194_l08

def residual (f : S → ℝ) (g : X → ℝ) (x : S) := f x - g x.val

theorem lemma_10_9_3 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b) :
    let k := (b-a)/3
    let g := p193_l34 f a b
    Continuous g ∧ IsBounded (range g) ∧ (∀ x, g x ∈ Icc (a+k) (b-k)) ∧
      IsGLB (range (residual f g)) (-k) ∧ IsLUB (range (residual f g)) k := by
  obtain ⟨regular,values,left,right⟩ := p194_l08 closed continuous lower upper order
  have error (x : S) : residual f (p193_l34 f a b) x ∈ Icc (-((b-a)/3)) ((b-a)/3) := by
    have lo := lower.1 (mem_range_self x)
    have hi := upper.1 (mem_range_self x)
    have limits := values x.val
    unfold residual
    by_cases small : f x ≤ a+(b-a)/3
    · rw [left _ ⟨x,small,rfl⟩]; constructor <;> linarith
    by_cases large : b-(b-a)/3 ≤ f x
    · rw [right _ ⟨x,large,rfl⟩]; constructor <;> linarith
    constructor <;> linarith [limits.1,limits.2]
  refine ⟨regular,(isBounded_Icc _ _).subset (range_subset_iff.mpr values),values,
    ⟨by rintro _ ⟨x,rfl⟩; exact (error x).1, ?_⟩,
    ⟨by rintro _ ⟨x,rfl⟩; exact (error x).2, ?_⟩⟩
  · intro c bound
    have less : c + (a+(b-a)/3) ≤ a := lower.2 (by
      rintro _ ⟨x,rfl⟩
      have below := bound (mem_range_self x)
      unfold residual at below
      linarith [(values x.val).1])
    linarith
  intro c bound
  have more : b ≤ c + (b-(b-a)/3) := upper.2 (by
    rintro _ ⟨x,rfl⟩
    have above := bound (mem_range_self x)
    unfold residual at above
    linarith [(values x.val).2])
  linarith
abbrev MiddleThirdCorrectionGivesExactSymmetricResidualBounds := @lemma_10_9_3

def errorScale (a b : ℝ) (n : ℕ) := (2/3 : ℝ)^n * ((b-a)/3)

def p194_l27 (f : S → ℝ) (a b : ℝ) : ℕ → X → ℝ
  | 0 => p193_l34 f a b
  | n+1 =>
    let previous := p194_l27 f a b n
    previous + p193_l34 (residual f previous) (-(errorScale a b n)) (errorScale a b n)
abbrev SuccessiveTietzeApproximations := @p194_l27

def stageBounds (f : S → ℝ) (a b : ℝ) (n : ℕ) :=
  let g := p194_l27 f a b n
  let r := errorScale a b n
  Continuous g ∧ IsBounded (range g) ∧ (∀ x, g x ∈ Icc (a+r) (b-r)) ∧
    IsGLB (range (residual f g)) (-r) ∧ IsLUB (range (residual f g)) r

theorem p304_l23 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b) :
    stageBounds f a b 0 := by
  simpa [stageBounds,p194_l27,errorScale] using lemma_10_9_3 closed continuous lower upper order
abbrev FirstTietzeStageHasTheClaimedRangeAndResidual := @p304_l23

theorem p304_l27 (closed : IsClosed S) (continuous : Continuous f) (order : a < b)
    {n : ℕ} (stage : stageBounds f a b n) :
    stageBounds f a b (n+1) ∧
    ∀ x, |p194_l27 f a b (n+1) x - p194_l27 f a b n x| ≤ errorScale a b n / 3 := by
  let g := p194_l27 f a b n
  let r := errorScale a b n
  let correction := p193_l34 (residual f g) (-r) r
  obtain ⟨regular,bounded,values,lower,upper⟩ := stage
  have positive : 0 < r := by unfold r errorScale; exact mul_pos (by positivity) (by linarith)
  have residualContinuous : Continuous (residual f g) :=
    continuous.sub (regular.comp continuous_subtype_val)
  obtain ⟨smooth,_,size,lo,hi⟩ := lemma_10_9_3 closed residualContinuous lower upper
    (show -r < r by linarith)
  have scale : errorScale a b (n+1) = (r - -r)/3 := by unfold r errorScale; rw [pow_succ]; ring
  have step (x : X) : |correction x| ≤ r/3 := by
    have bounds : correction x ∈ Icc (-r+(r - -r)/3) (r-(r - -r)/3) := size x
    rw [abs_le]; constructor <;> linarith [bounds.1,bounds.2]
  have next (x : X) : (g + correction) x ∈ Icc (a+errorScale a b (n+1))
      (b-errorScale a b (n+1)) := by
    have current : g x ∈ Icc (a+r) (b-r) := values x
    rw [scale,Pi.add_apply]
    constructor <;> linarith [current.1,current.2,(abs_le.mp (step x)).1,(abs_le.mp (step x)).2]
  have identity : residual f (g + correction) = residual (residual f g) correction := by
    funext x; simp [residual,sub_sub]
  refine ⟨⟨regular.add smooth,(isBounded_Icc _ _).subset (range_subset_iff.mpr next),next,?_⟩,?_⟩
  · change IsGLB (range (residual f (g + correction))) _ ∧ IsLUB (range (residual f (g + correction))) _
    rw [identity,scale]
    exact ⟨lo,hi⟩
  intro x
  change |g x + correction x - g x| ≤ r / 3
  simpa using step x
abbrev TietzeCorrectionAdvancesBothBoundsAndControlsTheIncrement := @p304_l27

theorem exercise_10_7 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b) (n : ℕ) :
    stageBounds f a b n ∧
    ∀ x, |p194_l27 f a b (n+1) x - p194_l27 f a b n x| ≤ errorScale a b n / 3 := by
  have stages (m : ℕ) : stageBounds f a b m := by
    induction m with
    | zero => exact p304_l23 closed continuous lower upper order
    | succ m previous => exact (p304_l27 closed continuous order previous).1
  exact ⟨stages n,(p304_l27 closed continuous order (stages n)).2⟩
abbrev AllFourTietzeInductionBoundsAtEveryPositiveStage := @exercise_10_7

theorem p194_l52 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b)
    {m n : ℕ} (later : m ≤ n) (x : X) :
    |p194_l27 f a b n x - p194_l27 f a b m x| ≤ errorScale a b m - errorScale a b n := by
  induction n, later using Nat.le_induction with
  | base => simp
  | succ n _ previous =>
    have increment := (exercise_10_7 closed continuous lower upper order n).2 x
    have scale : errorScale a b (n+1) = 2 * errorScale a b n / 3 := by
      unfold errorScale; rw [pow_succ]; ring
    rw [scale,abs_le]
    constructor <;> linarith [(abs_le.mp increment).1,(abs_le.mp increment).2,
      (abs_le.mp previous).1,(abs_le.mp previous).2]
abbrev TietzeDifferencesTelescopeUniformly := @p194_l52

theorem p194_l65 (a b : ℝ) : Tendsto (errorScale a b) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (2/3 : ℝ)^n * ((b-a)/3)) atTop (𝓝 0)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3)
      (by norm_num : (2 : ℝ)/3 < 1)).mul_const ((b-a)/3)
abbrev TheSymmetricResidualRadiusTendsToZero := p194_l65

theorem p194_l62 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) (order : a < b) :
    ∃ g : X → ℝ, UniformLimit (p194_l27 f a b) g ∧ Continuous g ∧
      (∀ x, g x ∈ Icc a b) ∧ ∀ s : S, g s.val = f s := by
  obtain ⟨_,⟨s,rfl⟩,_⟩ := lower.exists_between (lt_add_one a)
  letI : Nonempty X := ⟨s.val⟩
  have stage (n) := (exercise_10_7 closed continuous lower upper order n).1
  let approximant : ℕ → BMap X ℝ := fun n => ⟨p194_l27 f a b n,(stage n).2.1⟩
  have positive (n) : 0 < errorScale a b n := by
    unfold errorScale; exact mul_pos (by positivity) (by linarith)
  have cauchy : CauchySeq approximant := by
    apply Metric.cauchySeq_iff.mpr
    intro ε pos
    obtain ⟨N,small⟩ := eventually_atTop.mp ((p194_l65 a b).eventually (gt_mem_nhds pos))
    have compare (m n : ℕ) (late : N ≤ m) (later : m ≤ n) : dist (approximant m) (approximant n) < ε := by
      rw [dist_comm,example_7_4_3]
      exact lt_of_le_of_lt (ciSup_le (fun x => p194_l52 closed continuous lower upper order later x))
        ((sub_lt_self _ (positive n)).trans (small m late))
    refine ⟨N,fun m hm n hn => ?_⟩
    rcases le_total m n with first | second
    · exact compare m n hm first
    exact (dist_comm _ _).trans_lt (compare n m hn second)
  letI := (theorem_10_8_1 X ℝ).mpr inferInstance
  obtain ⟨limit,converges⟩ := cauchySeq_tendsto_of_complete cauchy
  have uniform : UniformLimit (p194_l27 f a b) limit.val :=
    (note_7_7_7_bounded approximant limit).mpr converges
  have pointwise := theorem_7_7_8 uniform
  refine ⟨limit.val,uniform,theorem_8_9_2 (fun n => (stage n).1) uniform,fun x => ?_,fun t => ?_⟩
  · apply isClosed_Icc.mem_of_tendsto (pointwise x)
    exact Eventually.of_forall fun n => by
      have bounds := (stage n).2.2.1 x
      constructor <;> linarith [bounds.1,bounds.2,positive n]
  apply dist_le_zero.mp
  refine le_of_tendsto_of_tendsto ((pointwise t.val).dist tendsto_const_nhds)
    (p194_l65 a b) (Eventually.of_forall fun n => ?_)
  change dist (p194_l27 f a b n t.val) (f t) ≤ errorScale a b n
  rw [dist_comm,Real.dist_eq,abs_le]
  exact ⟨(stage n).2.2.2.1.1 (mem_range_self t),(stage n).2.2.2.2.1 (mem_range_self t)⟩
abbrev TietzeApproximantsConvergeUniformlyToAContinuousExtension := @p194_l62

theorem theorem_10_9_4 (closed : IsClosed S) (continuous : Continuous f)
    (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) :
    ∃ g : X → ℝ, Continuous g ∧ IsBounded (range g) ∧ (∀ x : S, g x.val = f x) ∧
      IsGLB (range g) a ∧ IsLUB (range g) b := by
  have bounds (x : S) : f x ∈ Icc a b := ⟨lower.1 (mem_range_self x),upper.1 (mem_range_self x)⟩
  obtain ⟨_, ⟨x,rfl⟩, _⟩ := lower.exists_between (lt_add_one a)
  obtain ⟨g, inside, agrees⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    (⟨f,continuous⟩ : C(S,ℝ)) bounds ⟨_,bounds x⟩ closed
  have same (y : S) : g y.val = f y := DFunLike.congr_fun agrees y
  have contains : range f ⊆ range g := by rintro _ ⟨y,rfl⟩; exact ⟨y.val,same y⟩
  exact ⟨g,g.continuous,(isBounded_Icc a b).subset (range_subset_iff.mpr inside),same,
    ⟨by rintro _ ⟨y,rfl⟩; exact (inside y).1,fun _ h => lower.2 fun _ hy => h (contains hy)⟩,
    ⟨by rintro _ ⟨y,rfl⟩; exact (inside y).2,fun _ h => upper.2 fun _ hy => h (contains hy)⟩⟩
abbrev TietzeExtensionPreservesBothExactBounds := @theorem_10_9_4

end OSearcoid.MetricSpaces.Chapter10
