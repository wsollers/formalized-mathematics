import Tao.Analysis1.Chapter06.Laws
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Tao.Analysis1.Chapter06
open Chapter05 Filter Set
open scoped Topology

-- 150:40-151:4 Adjoin a top and a bottom to the real line.
abbrev definition_6_2_1 := EReal
abbrev ExtendedLine := definition_6_2_1

-- 151:4-7 Finite points are embedded real values.
def definition_6_2_1_finite (x : EReal) := ∃ r : ℝ, (r : EReal) = x
abbrev FinitePoint := definition_6_2_1_finite

-- 151:4-7 Infinite points are precisely the two endpoints.
def definition_6_2_1_infinite (x : EReal) := x = ⊤ ∨ x = ⊥
abbrev InfinitePoint := definition_6_2_1_infinite

-- 150:42-151:6 The endpoints are distinct and the two kinds of points complementary.
theorem p150_l42 (x : EReal) : (⊤ : EReal) ≠ ⊥ ∧ (FinitePoint x ↔ ¬InfinitePoint x) := by
  refine ⟨top_ne_bot,?_,?_⟩
  · rintro ⟨r,rfl⟩
    exact not_or.mpr ⟨EReal.coe_ne_top r,EReal.coe_ne_bot r⟩
  · intro h
    exact ⟨x.toReal,EReal.coe_toReal (fun e => h (.inl e)) (fun e => h (.inr e))⟩
abbrev FinitePointCriterion := p150_l42

-- 151:12-14 Negation extends the real operation and exchanges the endpoints.
theorem definition_6_2_2 (x : ℝ) :
    -((x:ℝ) : EReal) = ((-x : ℝ) : EReal) ∧ -(⊤ : EReal) = ⊥ ∧ -(⊥ : EReal) = ⊤ :=
  ⟨(EReal.coe_neg _).symm,EReal.neg_top,EReal.neg_bot⟩
abbrev ExtendedNegation := definition_6_2_2

-- 151:15-16 Double negation fixes every extended point.
theorem p151_l15 (x : EReal) : - -x = x := neg_neg _
abbrev ExtendedInvolution := p151_l15

-- 151:17-22 Extended weak order has the finite comparison and two endpoint clauses.
theorem definition_6_2_3 (x y : EReal) :
    x ≤ y ↔ (∃ r s : ℝ, (r:EReal) = x ∧ (s:EReal) = y ∧ r ≤ s) ∨ y = ⊤ ∨ x = ⊥ := by
  constructor
  · intro h
    by_cases ht : y = ⊤
    · exact .inr (.inl ht)
    by_cases hb : x = ⊥
    · exact .inr (.inr hb)
    have X := EReal.coe_toReal (h.trans_lt (lt_top_iff_ne_top.mpr ht)).ne hb
    have Y := EReal.coe_toReal ht ((bot_lt_iff_ne_bot.mpr hb).trans_le h).ne'
    exact .inl ⟨_,_,X,Y,EReal.coe_le_coe_iff.mp (by rw [X,Y]; exact h)⟩
  · rintro (⟨r,s,rfl,rfl,h⟩|rfl|rfl)
    · exact EReal.coe_le_coe_iff.mpr h
    · exact le_top
    · exact bot_le
abbrev ThreeOrderClauses := definition_6_2_3

-- 151:23-24 Strict order is weak order with equality excluded.
theorem definition_6_2_3_strict (x y : EReal) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne
abbrev StrictExtendedOrder := definition_6_2_3_strict

-- 151:25-25 Compare three, five and the two ends.
theorem examples_6_2_4 : ((3:ℝ):EReal) ≤ (5:ℝ) ∧ ((3:ℝ):EReal) < ⊤ ∧
    (⊥:EReal) < ⊤ ∧ ¬ ((3:ℝ):EReal) ≤ ⊥ :=
  ⟨EReal.coe_le_coe_iff.mpr (by norm_num),EReal.coe_lt_top _,bot_lt_top,
    (EReal.bot_lt_coe _).not_ge⟩
abbrev ThreeFiveAndEndpoints := examples_6_2_4

-- 151:30-30 Extended weak order is reflexive.
theorem proposition_6_2_5_a (x : EReal) : x ≤ x := le_rfl
abbrev ExtendedReflexivity := proposition_6_2_5_a

-- 151:31-32 The three order alternatives are exhaustive and pairwise exclusive.
theorem proposition_6_2_5_b (x y : EReal) :
    (x < y ∨ x = y ∨ y < x) ∧ ¬(x < y ∧ x = y) ∧ ¬(x < y ∧ y < x) ∧ ¬(x = y ∧ y < x) :=
  ⟨lt_trichotomy _ _,fun h => h.1.ne h.2,fun h => h.1.asymm h.2,fun h => h.2.ne' h.1⟩
abbrev ExtendedTrichotomy := proposition_6_2_5_b

-- 152:4-4 Comparisons compose.
theorem proposition_6_2_5_c (x y z : EReal) (h : x ≤ y) (k : y ≤ z) : x ≤ z := h.trans k
abbrev ExtendedTransitivity := proposition_6_2_5_c

-- 152:5-6 Negation reverses comparison.
theorem proposition_6_2_5_d (x y : EReal) (h : x ≤ y) : -y ≤ -x :=
  EReal.neg_le_neg_iff.mpr h
abbrev ReflectionReversesOrder := proposition_6_2_5_d

-- 153:35-36 Transport the finite strict comparison from the real order.
theorem exercise_6_2_1_hint (x y z : ℝ) (h : x < y) (k : y < z) :
    (x:EReal) < z := EReal.coe_lt_coe_iff.mpr ((RealOrderLaws x y z).2.2.1 h k)
abbrev FiniteOrderStep := exercise_6_2_1_hint

-- 153:34-36 Combine reflexivity, exclusive trichotomy, transitivity and reversal.
theorem exercise_6_2_1 (x y z : EReal) :
    x ≤ x ∧ ((x < y ∨ x = y ∨ y < x) ∧ ¬(x < y ∧ x = y) ∧ ¬(x < y ∧ y < x) ∧
    ¬(x = y ∧ y < x)) ∧ (x ≤ y → y ≤ z → x ≤ z) ∧ (x ≤ y → -y ≤ -x) :=
  ⟨ExtendedReflexivity x,ExtendedTrichotomy x y,ExtendedTransitivity x y z,
    ReflectionReversesOrder x y⟩
abbrev ExtendedOrderRules := exercise_6_2_1

-- 152:7-16 Addition with an absorbing top would invalidate left cancellation.
theorem p152_l11 : (⊤ : EReal) + (5:ℝ) = ⊤ ∧ (⊤ : EReal) + (3:ℝ) = ⊤ ∧
    (⊤ : EReal) + (5:ℝ) = ⊤ + (3:ℝ) ∧ ((5:ℝ):EReal) ≠ ((3:ℝ):EReal) :=
  ⟨EReal.top_add_coe _,EReal.top_add_coe _,(EReal.top_add_coe _).trans (EReal.top_add_coe _).symm,
    EReal.coe_injective.ne (by norm_num)⟩
abbrev TopCancellationFails := p152_l11

-- 152:20-23 Extended supremum uses the complete order, including on the empty set.
abbrev definition_6_2_6 := @sSup EReal _
abbrev ExtendedSetSup := definition_6_2_6

-- 152:24-25 On real images the value agrees with the Chapter 5 construction.
theorem definition_6_2_6_a (S : Set ℝ) : sSup (Real.toEReal '' S) = ExtendedSup S :=
  (isLUB_sSup _).unique (Chapter05.p133_l26 S)
abbrev RealImageSup := definition_6_2_6_a

-- 152:26-26 A set containing the top has top supremum.
theorem definition_6_2_6_b (S : Set EReal) (h : ⊤ ∈ S) : sSup S = ⊤ :=
  top_unique (le_sSup h)
abbrev SupWithTop := definition_6_2_6_b

-- 152:27-29 Removing the bottom has no effect, even if the remainder is empty.
theorem definition_6_2_6_c (S : Set EReal) : sSup S = sSup (S \ {⊥}) := by
  refine le_antisymm (sSup_le fun x hx => ?_) (sSup_le_sSup diff_subset)
  by_cases h : x = ⊥
  · rw [h]; exact bot_le
  · exact le_sSup ⟨hx,h⟩
abbrev DropBottom := definition_6_2_6_c

-- 152:30-33 Infimum is the negative supremum of the reflected set.
theorem definition_6_2_6_inf (S : Set EReal) : sInf S = -sSup ((fun x => -x) '' S) := by
  apply le_antisymm
  · apply EReal.le_neg.mpr
    apply sSup_le
    rintro _ ⟨x,hx,rfl⟩
    exact EReal.neg_le_neg_iff.mpr (sInf_le hx)
  · exact le_sInf fun x hx => EReal.neg_le.mpr (le_sSup ⟨x,hx,rfl⟩)
abbrev ReflectExtendedSupremum := definition_6_2_6_inf

-- 153:38-40 Split off top, then bottom, leaving only the real preimage for Chapter 5.
theorem exercise_6_2_2_hint (S : Set EReal) (h : ⊤ ∉ S) :
    sSup S = ExtendedSup (Real.toEReal ⁻¹' S) := by
  rw [DropBottom S,← RealImageSup]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,b⟩
    have e := EReal.coe_toReal (show x ≠ ⊤ from fun eq => h (eq ▸ hx)) (show x ≠ ⊥ from b)
    exact ⟨_,show (x.toReal:EReal) ∈ S by rw [e]; exact hx,e⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨hr,EReal.coe_ne_bot _⟩
abbrev ReduceToRealMembers := exercise_6_2_2_hint

-- 153:27-27 Each member lies between its two extrema.
theorem theorem_6_2_11_a (S : Set EReal) (x : EReal) (h : x ∈ S) :
    x ≤ sSup S ∧ sInf S ≤ x := ⟨le_sSup h,sInf_le h⟩
abbrev MemberBounds := theorem_6_2_11_a

-- 153:28-29 Every upper bound dominates the supremum.
theorem theorem_6_2_11_b (S : Set EReal) (M : EReal) (h : ∀ x ∈ S, x ≤ M) : sSup S ≤ M :=
  sSup_le h
abbrev LeastExtendedUpper := theorem_6_2_11_b

-- 153:30-32 Every lower bound lies below the infimum.
theorem theorem_6_2_11_c (S : Set EReal) (M : EReal) (h : ∀ x ∈ S, M ≤ x) : M ≤ sInf S :=
  le_sInf h
abbrev GreatestExtendedLower := theorem_6_2_11_c

-- 153:37-40 Both universal properties, with no nonemptiness assumption.
theorem exercise_6_2_2 (S : Set EReal) : IsLUB S (sSup S) ∧ IsGLB S (sInf S) :=
  ⟨⟨fun x hx => (MemberBounds S x hx).1,fun M h => LeastExtendedUpper S M (fun _ hx => h hx)⟩,
    ⟨fun x hx => (MemberBounds S x hx).2,fun M h => GreatestExtendedLower S M (fun _ hx => h hx)⟩⟩
abbrev UniversalExtendedExtrema := exercise_6_2_2

def lifted (a : Stream) (n : ℕ) : EReal := a n

-- 150:25-31 Positive and negative counts escape to opposite infinities, not real limits.
theorem p150_l25 :
    Tendsto (lifted count) atTop (𝓝 ⊤) ∧
    Tendsto (lifted (fun n => -count n)) atTop (𝓝 ⊥) ∧
    Diverges count ∧ Diverges (fun n => -count n) := by
  have h : Tendsto count atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    unfold count
    linarith
  refine ⟨EReal.tendsto_coe_nhds_top_iff.mpr h,EReal.tendsto_coe_nhds_bot_iff.mpr
    (tendsto_neg_atTop_atBot.comp h),CountsDiverge.2,?_⟩
  rintro ⟨x,hx⟩
  exact CountsDiverge.2 ⟨-x,by simpa using (Tendsto.neg hx)⟩
abbrev OppositeEscapes := p150_l25

theorem noCrossedLimit (a : Stream)
    (h : ∀ N, ∃ i ≥ N, 1 ≤ a i) (k : ∀ N, ∃ i ≥ N, a i ≤ -1) :
    ¬∃ x, Tendsto (lifted a) atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  rcases lt_or_ge x (0:EReal) with neg|pos
  · obtain ⟨N,H⟩ := eventually_atTop.1 (hx.eventually (gt_mem_nhds neg))
    obtain ⟨i,hi,q⟩ := h N
    exact (H i hi).not_ge (EReal.coe_le_coe_iff.mpr (show 0 ≤ a i by linarith))
  · have b : ((-1:ℝ):EReal) < x :=
      (EReal.coe_lt_coe_iff.mpr (show (-1:ℝ) < 0 by norm_num)).trans_le pos
    obtain ⟨N,H⟩ := eventually_atTop.1 (hx.eventually (lt_mem_nhds b))
    obtain ⟨i,hi,q⟩ := k N
    exact (H i hi).not_ge (EReal.coe_le_coe_iff.mpr q)

def signedR (i : ℕ) := alternating i * count i

-- 150:31-39 Neither the signs nor the alternating signed counts converge even in the extended line.
theorem p150_l31 :
    (¬∃ x, Tendsto (lifted alternating) atTop (𝓝 x)) ∧
    (¬∃ x, Tendsto (lifted signedR) atTop (𝓝 x)) ∧ Diverges signedR := by
  have p (i : ℕ) : 1 ≤ count i := by
    unfold count
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have h : ¬∃ x, Tendsto (lifted signedR) atTop (𝓝 x) := by
    apply noCrossedLimit
    · exact fun N => ⟨2*N,by omega,by simpa [signedR,alternating,pow_mul] using p (2*N)⟩
    · exact fun N => ⟨2*N+1,by omega,by
        simpa [signedR,alternating,pow_succ,pow_mul] using neg_le_neg (p (2*N+1))⟩
  refine ⟨noCrossedLimit _ (fun N => ⟨2*N,by omega,by norm_num [alternating,pow_mul]⟩)
    (fun N => ⟨2*N+1,by omega,by norm_num [alternating,pow_succ,pow_mul]⟩),h,?_⟩
  rintro ⟨x,hx⟩
  exact h ⟨x,EReal.tendsto_coe.mpr hx⟩
abbrev TwoOscillations := p150_l31

-- 152:34-153:5 Negative integers with bottom have maximum negative one and minimum bottom.
theorem example_6_2_7 :
    let S := insert (⊥ : EReal) (range (lifted (fun n => -count n)))
    sSup S = ((-1:ℝ):EReal) ∧ sInf S = ⊥ := by
  intro S
  refine ⟨le_antisymm (sSup_le ?_) (le_sSup ?_),bot_unique (sInf_le (mem_insert _ _))⟩
  · rintro x (rfl|⟨n,rfl⟩)
    · exact bot_le
    · apply EReal.coe_le_coe_iff.mpr
      simp [count]
  · exact Or.inr ⟨0,by simp [lifted,count]⟩
abbrev NegativeIntegersWithBottom := example_6_2_7

-- 153:4-5 Removing bottom keeps the same supremum; reflection places top in the reflected set.
theorem example_6_2_7_reflected :
    let S := insert (⊥ : EReal) (range (lifted (fun n => -count n)))
    sSup (S \ {⊥}) = ((-1:ℝ):EReal) ∧ sSup ((fun x => -x) '' S) = ⊤ := by
  intro S
  refine ⟨(DropBottom S).symm.trans NegativeIntegersWithBottom.1,SupWithTop _ ?_⟩
  exact ⟨⊥,mem_insert _ _,EReal.neg_bot⟩
abbrev ReflectedIntegersWithTop := example_6_2_7_reflected

-- 153:6-8 Nines have a minimum but approach their missing supremum from below.
theorem example_6_2_8 :
    let S := range (lifted ninesR)
    sInf S = ((0.9:ℝ):EReal) ∧ sSup S = ((1:ℝ):EReal) ∧ ((1:ℝ):EReal) ∉ S := by
  intro S
  have lt (i) : lifted ninesR i < ((1:ℝ):EReal) :=
    EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (by positivity))
  refine ⟨le_antisymm (sInf_le ⟨0,by norm_num [lifted,ninesR]⟩) (le_sInf ?_),
    le_antisymm (sSup_le ?_) (le_of_tendsto (EReal.tendsto_coe.mpr NinesLimit)
      (Eventually.of_forall fun i => le_sSup (mem_range_self i))),?_⟩
  · rintro _ ⟨i,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (show 0.9 ≤ ninesR i by
      linarith [(abs_le.mp (NinesBudgets.1.2 i)).1])
  · rintro _ ⟨i,rfl⟩
    exact (lt i).le
  · rintro ⟨i,hi⟩
    exact (lt i).ne hi
abbrev NinesExtrema := example_6_2_8

-- 153:9-10 Positive integer values have minimum one and infinite supremum.
theorem example_6_2_9 :
    sInf (range (lifted count)) = ((1:ℝ):EReal) ∧ sSup (range (lifted count)) = ⊤ := by
  refine ⟨le_antisymm (sInf_le ⟨0,by simp [lifted,count]⟩) (le_sInf ?_),
    top_unique (le_of_tendsto OppositeEscapes.1 (Eventually.of_forall fun i =>
      le_sSup (mem_range_self i)))⟩
  rintro _ ⟨n,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (by simp [count])
abbrev CountExtrema := example_6_2_9

-- 153:11-13 The empty set has reversed extreme endpoints.
theorem example_6_2_10 : sSup (∅ : Set EReal) = ⊥ ∧ sInf (∅ : Set EReal) = ⊤ :=
  ⟨sSup_empty,sInf_empty⟩
abbrev EmptyExtrema := example_6_2_10

-- 153:12-22 The bounds pass each other precisely for the empty set.
theorem example_6_2_10_only (S : Set EReal) : sSup S < sInf S ↔ S = ∅ := by
  constructor
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun x hx => h.not_ge ((sInf_le hx).trans (le_sSup hx))
  · rintro rfl
    rw [EmptyExtrema.1,EmptyExtrema.2]
    exact bot_lt_top
abbrev CrossedExtrema := example_6_2_10_only

end Tao.Analysis1.Chapter06
