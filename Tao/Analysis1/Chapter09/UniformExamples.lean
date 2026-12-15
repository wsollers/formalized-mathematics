import Tao.Analysis1.Chapter09.Uniform

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

def firstIndex (i : ℕ) : ℝ := i+1
def halfFrac (i : ℕ) : ℝ := 1/(2*firstIndex i)
def nextToIndex (i : ℕ) : ℝ := firstIndex i + unitFrac i
def reciprocal (x : ℝ) := 1/x

private theorem indexPos (i : ℕ) : 0 < firstIndex i := by unfold firstIndex; positivity

private theorem imageIndex (i : ℕ) : reciprocal (unitFrac i) = firstIndex i := by
  simp [reciprocal,unitFrac,firstIndex]

-- 263:29-33 At offset i the denominators are i+1 and twice i+1, both positive.
theorem example_9_9_10_inputs :
    (∀ i, unitFrac i ∈ Ioo (0:ℝ) 2) ∧ (∀ i, halfFrac i ∈ Ioo (0:ℝ) 2) ∧
    Approaches halfFrac 0 ∧ paired unitFrac halfFrac := by
  have t : Approaches halfFrac 0 := by
    have e : halfFrac = fun i => unitFrac i / 2 := by
      funext i
      change 1/(2*firstIndex i) = 1/firstIndex i/2
      have p := indexPos i
      field_simp <;> ring
    rw [e]
    simpa using (show Tendsto unitFrac atTop (𝓝 0) from UnitFractionLimit).div_const 2
  refine ⟨fun i => ⟨fracPos _,?_⟩,fun i => ⟨by unfold halfFrac firstIndex; positivity,?_⟩,
    t,(PairDifference _ _).mpr ?_⟩
  · unfold unitFrac
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · unfold halfFrac firstIndex
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · simpa using (Tendsto.sub UnitFractionLimit t)
abbrev SmallReciprocalPair := example_9_9_10_inputs

-- 263:34-37 The image difference is minus the one-based index, not a null stream.
theorem example_9_9_10_outputs :
    (∀ i, reciprocal (unitFrac i) - reciprocal (halfFrac i) = -firstIndex i) ∧
    ¬paired (reciprocal ∘ unitFrac) (reciprocal ∘ halfFrac) := by
  have h (i : ℕ) : reciprocal (unitFrac i) - reciprocal (halfFrac i) = -firstIndex i := by
    rw [imageIndex]
    simp [reciprocal,halfFrac]
    <;> ring
  refine ⟨h,fun k => ?_⟩
  obtain ⟨N,l⟩ := (WeakLimitCriterion _ _).mp ((PairDifference _ _).mp k) (1/2) (by norm_num)
  have v := l N le_rfl
  simp only [Function.comp_apply,h,sub_zero,abs_neg,abs_of_pos (indexPos N),firstIndex] at v
  rw [abs_of_nonneg (by positivity)] at v
  linarith [Nat.cast_nonneg (α := ℝ) N]
abbrev ReciprocalPairEscapes := example_9_9_10_outputs

-- 263:29-40 Shifting the first label to offset zero gives the failed uniform test.
theorem example_9_9_10 : ¬CommonRadius (Ioo 0 2) reciprocal :=
  fun h => ReciprocalPairEscapes.2 ((exercise_9_9_2.mp h) _ _
    SmallReciprocalPair.1 SmallReciprocalPair.2.1 SmallReciprocalPair.2.2.2)
abbrev ReciprocalNotUniform := example_9_9_10

-- 262:7-11 The open segment gives continuity without uniform continuity.
theorem example_9_9_4 : ContinuousOn reciprocal (Ioo 0 2) ∧ ¬CommonRadius (Ioo 0 2) reciprocal :=
  ⟨OpenSegmentReciprocal.1,ReciprocalNotUniform⟩
abbrev PointwiseOnly := example_9_9_4

-- 263:47-51 The two one-based streams differ by a negative unit fraction.
theorem example_9_9_11_inputs : paired firstIndex nextToIndex := by
  apply (PairDifference _ _).mpr
  simpa [nextToIndex] using (Tendsto.neg UnitFractionLimit)
abbrev NearbyLargeArguments := example_9_9_11_inputs

-- 263:52-63 The additional reciprocal square prevents even weak two-closeness.
theorem example_9_9_11_outputs (i : ℕ) :
    nextToIndex i ^ 2 = firstIndex i ^ 2 + 2 + 1 / firstIndex i ^ 2 ∧
    2 < |firstIndex i ^ 2 - nextToIndex i ^ 2| := by
  have p := indexPos i
  have k : nextToIndex i ^ 2 = firstIndex i ^ 2 + 2 + 1 / firstIndex i ^ 2 := by
    change (firstIndex i + 1 / firstIndex i)^2 = _
    field_simp
    <;> ring
  exact ⟨k,lt_of_lt_of_le (by linarith [show 0 < 1 / firstIndex i ^ 2 by positivity])
    (neg_le_abs (firstIndex i ^ 2 - nextToIndex i ^ 2))⟩
abbrev SquareSeparation := example_9_9_11_outputs

-- 263:41-64 Squaring is continuous but cannot have a common radius on the whole line.
theorem example_9_9_11 : Continuous (fun x : ℝ => x^2) ∧ ¬CommonRadius univ (·^2) := by
  refine ⟨by fun_prop,fun h => ?_⟩
  obtain ⟨N,k⟩ := (exercise_9_9_2.mp h) firstIndex nextToIndex
    (fun _ => mem_univ _) (fun _ => mem_univ _) NearbyLargeArguments 2 (by norm_num)
  exact (SquareSeparation N).2.not_ge (k N le_rfl)
abbrev SquareNotUniform := example_9_9_11

variable {X E : Set ℝ} {f : ℝ → ℝ} {a : Stream}

-- 266:11-11 Obtain one input budget for all pairs of tail terms.
theorem exercise_9_9_3_hint (h : CommonRadius X f) (m : ∀ i, a i ∈ X)
    (k : RealCauchy a) (e : ℝ) (p : 0 < e) : RealTailSteady e (f ∘ a) := by
  obtain ⟨d,q,w⟩ := h e p
  obtain ⟨_,N,u⟩ := (WeakPairCriterion _).mp k d q
  exact ⟨p,N,fun i s j t => w _ (m i) _ (m j) (u i s j t)⟩
abbrev CauchyImageTail := @exercise_9_9_3_hint

-- 266:11-11 Apply the common-radius definition directly.
theorem exercise_9_9_3 (h : CommonRadius X f) (m : ∀ i, a i ∈ X)
    (k : RealCauchy a) : RealCauchy (f ∘ a) :=
  (WeakPairCriterion _).mpr (exercise_9_9_3_hint h m k)
abbrev CauchyImageProof := @exercise_9_9_3

-- 264:4-12 Uniform maps preserve Cauchy streams even when their limits are outside X.
abbrev proposition_9_9_12 := @exercise_9_9_3
abbrev UniformCauchyImage := @proposition_9_9_12

-- 264:13-20 The reciprocal image of the one-based null stream violates Cauchy boundedness.
theorem example_9_9_13 :
    RealCauchy unitFrac ∧ ¬RealCauchy (reciprocal ∘ unitFrac) ∧ ¬CommonRadius (Ioo 0 2) reciprocal := by
  have k := ConvergentCauchy _ ⟨_,UnitFractionLimit⟩
  have b : ¬RealCauchy (reciprocal ∘ unitFrac) := by
    intro t
    obtain ⟨M,_,w⟩ := CauchyMajorant _ t
    obtain ⟨n,l⟩ := exists_nat_gt M
    have v := w n
    rw [Function.comp_apply,imageIndex,abs_of_pos (indexPos _),firstIndex] at v
    linarith
  exact ⟨k,b,fun h => b (exercise_9_9_3 h SmallReciprocalPair.1 k)⟩
abbrev ReciprocalCauchyFailure := example_9_9_13

-- 263:17-20 Without membership of the input limit, a continuous map can destroy convergence.
theorem remark_9_9_9_counterexample : ContinuousOn reciprocal (Ioo 0 2) ∧
    (∀ i, unitFrac i ∈ Ioo (0:ℝ) 2) ∧ Approaches unitFrac 0 ∧ (0:ℝ) ∉ Ioo (0:ℝ) 2 ∧
    ¬Converges (reciprocal ∘ unitFrac) :=
  ⟨PointwiseOnly.1,SmallReciprocalPair.1,UnitFractionLimit,by simp,
    fun h => ReciprocalCauchyFailure.2.1 (ConvergentCauchy _ h)⟩
abbrev MissingInputLimit := remark_9_9_9_counterexample

-- 263:17-20 The limit must belong to the domain for ordinary continuity to suffice.
theorem remark_9_9_9_corrected (h : ContinuousOn f X) (m : ∀ i, a i ∈ X)
    (t : ∃ x ∈ X, Approaches a x) : Converges (f ∘ a) := by
  obtain ⟨x,n,k⟩ := t
  exact ⟨f x,remark_9_4_8 n (h x n) a m k⟩
abbrev ConvergenceWithinDomain := @remark_9_9_9_corrected

-- 266:12-12 Complete one image stream; compare every other approach to it via pairs.
theorem exercise_9_9_4 (h : CommonRadius X f) {x : ℝ} (m : AdherentTo X x) :
    ∃ L, HasValue X f x L := by
  obtain ⟨u,n,t⟩ := (AdherentSequence _ _).mp m
  obtain ⟨L,k⟩ := (theorem_6_4_18 _).mp (exercise_9_9_3 h n (ConvergentCauchy _ ⟨_,t⟩))
  refine ⟨L,(exercise_9_3_1 m).mpr fun v s w => ?_⟩
  have p : paired v u := (PairDifference _ _).mpr (by simpa using Tendsto.sub w t)
  have z := (PairDifference _ _).mp ((exercise_9_9_2.mp h) v u s n p)
  simpa [Approaches,definition_6_1_5,Function.comp_def] using Tendsto.add z k
abbrev UniformBoundaryProof := @exercise_9_9_4

-- 264:21-24 The boundary limit is finite without assuming membership.
abbrev corollary_9_9_14 := @exercise_9_9_4
abbrev UniformBoundaryLimit := @corollary_9_9_14

-- 266:12-14 A finite limit at zero would pair both image streams and make each Cauchy.
theorem exercise_9_9_4_alternate :
    (¬∃ L, HasValue (Ioo 0 2) reciprocal 0 L) ∧ ¬CommonRadius (Ioo 0 2) reciprocal := by
  have m := (AdherentSequence (Ioo 0 2) 0).mpr ⟨_,SmallReciprocalPair.1,UnitFractionLimit⟩
  have k : ¬∃ L, HasValue (Ioo 0 2) reciprocal 0 L := by
    rintro ⟨L,l⟩
    have p := (exercise_9_3_1 m).mp l _ SmallReciprocalPair.1 UnitFractionLimit
    have q := (exercise_9_3_1 m).mp l _ SmallReciprocalPair.2.1 SmallReciprocalPair.2.2.1
    exact ReciprocalPairEscapes.2 ((PairDifference _ _).mpr (by simpa using Tendsto.sub p q))
  exact ⟨k,fun h => k (exercise_9_9_4 h m)⟩
abbrev ReciprocalBoundaryFailure := exercise_9_9_4_alternate

-- 266:15-18 Extract a Cauchy selection in the bounded input set; its limit need not lie there.
theorem exercise_9_9_5_hint (h : CommonRadius X f) (s : E ⊆ X) (b : Confined E)
    (m : ∀ i, a i ∈ E) : ∃ k : ℕ → ℕ, StrictMono k ∧ RealBounded (f ∘ a ∘ k) := by
  obtain ⟨M,p,l⟩ := b
  obtain ⟨u,x,⟨k,t,e⟩,w,_⟩ := BolzanoWeierstrass a ⟨M,p,fun i => abs_le.mpr (l (m i))⟩
  have r : Approaches (a ∘ k) x := by rwa [show a ∘ k = u from (funext e).symm]
  exact ⟨k,t,CauchyMajorant _ (exercise_9_9_3 h (fun i => s (m (k i))) (ConvergentCauchy _ ⟨_,r⟩))⟩
abbrev BoundedImageSelection := @exercise_9_9_5_hint

-- 266:15-18 An image escaping every threshold would contradict the selected bound.
theorem exercise_9_9_5 (h : CommonRadius X f) (s : E ⊆ X) (b : Confined E) :
    Confined (f '' E) := by
  by_contra k
  obtain ⟨u,t⟩ := EscapingPoints _ k
  choose a m e using fun i => (t i).1
  obtain ⟨v,p,M,_,l⟩ := exercise_9_9_5_hint h s b m
  obtain ⟨j,r⟩ := exists_nat_gt M
  have d : (j:ℝ) ≤ v j := by exact_mod_cast SelectorDominates v p j
  have w := l j
  change |f (a (v j))| ≤ M at w
  rw [e] at w
  exact (r.trans_le d).not_ge ((t (v j)).2.le.trans w)
abbrev UniformBoundedImageProof := @exercise_9_9_5

-- 264:25-30 The image of any bounded subset is bounded.
abbrev proposition_9_9_15 := @exercise_9_9_5
abbrev UniformBoundedImage := @proposition_9_9_15

end Tao.Analysis1.Chapter09
