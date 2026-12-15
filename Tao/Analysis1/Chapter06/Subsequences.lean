import Tao.Analysis1.Chapter06.StandardLimits
import Tao.Analysis1.Chapter06.InfinitePoints
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Nat.Find

noncomputable section
namespace Tao.Analysis1.Chapter06
open Filter Set
open scoped Topology

-- 166:34-42 Both streams start at zero; the selector is strictly increasing, not necessarily onto.
def definition_6_6_1 (b a : Stream) :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, b i = a (f i)
abbrev Subsequence := definition_6_6_1

-- 166:40-42 The adjacent-index test is equivalent to strict monotonicity.
theorem definition_6_6_1_iff (f : ℕ → ℕ) :
    StrictMono f ↔ ∀ i, f i < f (i+1) :=
  ⟨fun h i => h (Nat.lt_succ_self i),strictMono_nat_of_lt_succ⟩
abbrev SelectorCriterion := definition_6_6_1_iff

-- 167:4-14 Even offsets form a subsequence but miss index one.
theorem example_6_6_2 (a : Stream) :
    Subsequence (fun n => a (2*n)) a ∧ ¬Function.Surjective (fun n : ℕ => 2*n) := by
  refine ⟨⟨fun n => 2*n,fun _ _ h => by dsimp only; omega,fun _ => rfl⟩,fun h => ?_⟩
  obtain ⟨n,p⟩ := h 1
  change 2*n = 1 at p
  omega
abbrev EvenSelection := example_6_6_2

-- 167:9-10 All allowed selectors are injective.
theorem example_6_6_2_injective (f : ℕ → ℕ) (h : StrictMono f) : Function.Injective f :=
  h.injective
abbrev SelectorInjective := example_6_6_2_injective

-- 169:7-7 Identity and composition supply the two selectors.
theorem exercise_6_6_1 (a b c : Stream) :
    Subsequence a a ∧ (Subsequence b a → Subsequence c b → Subsequence c a) := by
  refine ⟨⟨id,strictMono_id,fun _ => rfl⟩,?_⟩
  rintro ⟨f,h,p⟩ ⟨g,k,q⟩
  exact ⟨f ∘ g,h.comp k,fun i => (q i).trans (p (g i))⟩
abbrev ComposeSelectors := exercise_6_6_1

-- 167:23-29 The subsequence relation is reflexive.
theorem lemma_6_6_4_refl (a : Stream) : Subsequence a a := (ComposeSelectors a a a).1
abbrev SubsequenceRefl := lemma_6_6_4_refl

-- 167:29-38 The subsequence relation is transitive.
theorem lemma_6_6_4_trans (a b c : Stream) :
    Subsequence b a → Subsequence c b → Subsequence c a := (ComposeSelectors a b c).2
abbrev SubsequenceTrans := lemma_6_6_4_trans

-- 167:21-22 The even counts omit the second term, so the reverse selection is impossible.
theorem p167_l21 : Subsequence (fun n => count (2*n)) count ∧
    ¬Subsequence count (fun n => count (2*n)) := by
  refine ⟨(EvenSelection _).1,?_⟩
  rintro ⟨f,_,p⟩
  have h := p 1
  unfold count at h
  have q : 1 = 2*f 1 := by exact_mod_cast (add_right_cancel h)
  omega
abbrev SelectionNotSymmetric := p167_l21

-- 169:8-11 Opposite phases of alternating signs are different but each is a shift of the other.
theorem exercise_6_6_2 :
    alternating ≠ signsOne ∧ Subsequence alternating signsOne ∧ Subsequence signsOne alternating := by
  refine ⟨fun h => ?_,⟨fun i => i+1,fun _ _ h => by dsimp only; omega,fun i => ?_⟩,
    ⟨fun i => i+1,fun _ _ h => by dsimp only; omega,fun i => rfl⟩⟩
  · have k := congrFun h 0
    norm_num [signsOne,alternating] at k
  · simp [signsOne,alternating,pow_succ]
abbrev MutualProperSelections := exercise_6_6_2

-- 169:21-22 Increasing selectors tend to infinity and identity gives the converse.
theorem exercise_6_6_4 (a : Stream) (L : ℝ) :
    Approaches a L ↔ ∀ b, Subsequence b a → Approaches b L := by
  constructor
  · rintro h b ⟨f,hf,e⟩
    rw [show b = a ∘ f from funext e]
    exact Tendsto.comp h hf.tendsto_atTop
  · exact fun h => h a (SubsequenceRefl _)
abbrev AllSelectionsProof := exercise_6_6_4

-- 167:41-49 A given limit works for the stream exactly when it works for every subsequence.
theorem proposition_6_6_5 (a : Stream) (L : ℝ) :
    Approaches a L ↔ ∀ b, Subsequence b a → Approaches b L := AllSelectionsProof a L
abbrev AllSelections := proposition_6_6_5

-- 169:23-26 The eligible indices for step j+1 are nonempty beyond any predecessor.
theorem exercise_6_6_5_hint (a : Stream) (L : ℝ) (h : LimitPoint a L) (j prev : ℕ) :
    ∃ n, prev < n ∧ |a n-L| ≤ unitFrac j :=
  (h _ (fracPos j)).2 (prev+1)
abbrev RecurrentCandidates := exercise_6_6_5_hint

open Classical in
def firstHits (a : Stream) (L : ℝ) (h : LimitPoint a L) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.find (RecurrentCandidates a L h j (firstHits a L h j))

-- 169:23-26 Start at zero, then choose the least eligible index using the reciprocal of the new label.
theorem exercise_6_6_5_min (a : Stream) (L : ℝ) (h : LimitPoint a L) :
    firstHits a L h 0 = 0 ∧ ∀ j,
      IsLeast {n | firstHits a L h j < n ∧ |a n-L| ≤ unitFrac j} (firstHits a L h (j+1)) := by
  classical
  refine ⟨rfl,fun j => ?_⟩
  rw [firstHits]
  exact ⟨Nat.find_spec _,fun _ q => Nat.find_min' _ q⟩
abbrev FirstRecurrentHit := exercise_6_6_5_min

-- 169:23-26 The chosen tail is squeezed by unit fractions; conversely a selector dominates identity.
theorem exercise_6_6_5 (a : Stream) (L : ℝ) :
    LimitPoint a L ↔ ∃ b, Subsequence b a ∧ Approaches b L := by
  constructor
  · intro h
    let f := firstHits a L h
    have H := (FirstRecurrentHit a L h).2
    have m : StrictMono f := strictMono_nat_of_lt_succ fun j => (H j).1.1
    refine ⟨a ∘ f,⟨f,m,fun _ => rfl⟩,(ShiftLimit _ _ 1).mpr ((WeakLimitCriterion _ _).mpr ?_)⟩
    intro e he
    obtain ⟨N,p⟩ := (WeakLimitCriterion _ _).mp UnitFractionLimit e he
    exact ⟨N,fun i hi => (H i).1.2.trans (by simpa [abs_of_pos (fracPos i)] using p i hi)⟩
  · rintro ⟨b,⟨f,m,H⟩,h⟩ e p
    obtain ⟨K,q⟩ := (WeakLimitCriterion _ _).mp h e p
    refine ⟨p,fun N => ⟨f (max N K),(le_max_left _ _).trans (m.id_le _),?_⟩⟩
    rw [← H]
    exact q _ (le_max_right _ _)
abbrev SomeSelectionProof := exercise_6_6_5

-- 168:4-12 A real limit point is exactly a limit of some subsequence.
theorem proposition_6_6_6 (a : Stream) (L : ℝ) :
    LimitPoint a L ↔ ∃ b, Subsequence b a ∧ Approaches b L := SomeSelectionProof a L
abbrev SomeSelection := proposition_6_6_6

-- 168:13-17 A limit point guarantees at least one convergent selection, not necessarily every selection.
theorem remark_6_6_7 :
    LimitPoint alternating 1 ∧ (∃ b, Subsequence b alternating ∧ Approaches b 1) ∧
    ¬(∀ b, Subsequence b alternating → Approaches b 1) :=
  ⟨AlternatingSignPoints.1,(SomeSelection _ _).mp AlternatingSignPoints.1,
    fun h => OscillationObstruction.2.2 ⟨1,h _ (SubsequenceRefl _)⟩⟩
abbrev ExistentialVersusUniversal := remark_6_6_7

-- 168:15-17 The stronger reading excluding all-subsequence convergence fails on a constant.
theorem remark_6_6_7_counterexample :
    LimitPoint (fun _ => 1) 1 ∧ (∀ b, Subsequence b (fun _ => 1) → Approaches b 1) :=
  ⟨(RecurrenceAtLimit _ _ (ConstantLimit 1)).1,(AllSelections _ _).mp (ConstantLimit 1)⟩
abbrev AllMayConverge := remark_6_6_7_counterexample

-- 168:21-35 Bolzano-Weierstrass with a selector converging specifically to the finite upper endpoint.
theorem theorem_6_6_8 (a : Stream) (h : RealBounded a) :
    ∃ b x, Subsequence b a ∧ Approaches b x ∧ UpperLimit a = x := by
  obtain ⟨x,hx⟩ := (BoundedFiniteLimits a h).2
  obtain ⟨b,k,t⟩ := (SomeSelection a x).mp ((FiniteEndpointPoints _ _).1 hx.symm)
  exact ⟨b,x,k,t,hx.symm⟩
abbrev BolzanoWeierstrass := theorem_6_6_8

-- 168:36-37 One can instead select convergence to the lower endpoint.
theorem p168_l36 (a : Stream) (h : RealBounded a) :
    ∃ b x, Subsequence b a ∧ Approaches b x ∧ LowerLimit a = x := by
  obtain ⟨x,hx⟩ := (BoundedFiniteLimits a h).1
  obtain ⟨b,k,t⟩ := (SomeSelection a x).mp ((FiniteEndpointPoints _ _).2 hx.symm)
  exact ⟨b,x,k,t,hx.symm⟩
abbrev LowerEndpointSelection := p168_l36

-- 168:38-43 Counts are unbounded and every subsequence diverges.
theorem remark_6_6_9 : ¬RealBounded count ∧ ∀ b, Subsequence b count → Diverges b := by
  refine ⟨CountsDiverge.1,fun b h => ?_⟩
  rintro ⟨x,t⟩
  have k := (SomeSelection count x).mpr ⟨b,h,t⟩
  exact (EReal.coe_lt_top x).not_ge (EqualInfiniteEndpoints.2.1.ge.trans (LimitPointBounds _ _ k).1)
abbrev NoCountSelection := remark_6_6_9

-- 168:43-45 Closed bounded intervals are compact; unbounded sets, including the whole line, are not.
theorem remark_6_6_9_compact (M : ℝ) :
    IsCompact (Icc (-M) M) ∧ (∀ S : Set ℝ, ¬(BddAbove S ∧ BddBelow S) → ¬IsCompact S) ∧
    ¬IsCompact (univ : Set ℝ) := by
  refine ⟨isCompact_Icc,fun S h k => h ⟨k.bddAbove,k.bddBelow⟩,fun h => ?_⟩
  obtain ⟨x,hx⟩ := h.bddAbove
  exact (lt_add_one x).not_ge (hx (mem_univ (x+1)))
abbrev CompactIntervalNotLine := remark_6_6_9_compact

def mixed (n : ℕ) : ℝ :=
  if n%2 = 0 then envelope (n/2) else powers (1/10) (n/2)

-- 166:27-32 The odd and even components converge to zero and one, respectively.
theorem p166_l27 : Approaches (powers (1/10)) 0 ∧ Approaches envelope 1 :=
  ⟨GeometricLimit _ (by norm_num) (by norm_num),envelopeLimit⟩
abbrev MixedComponentLimits := p166_l27

-- 167:15-20 Using the interleaving on PDF 166, even and odd offsets give the two displayed streams.
theorem example_6_6_3 : Subsequence envelope mixed ∧ Subsequence (powers (1/10)) mixed := by
  refine ⟨⟨fun n => 2*n,fun _ _ h => by dsimp only; omega,fun n => ?_⟩,
    ⟨fun n => 2*n+1,fun _ _ h => by dsimp only; omega,fun n => ?_⟩⟩
  · simp [mixed]
  · simp [mixed,show (2*n+1)%2 ≠ 0 by omega,show (2*n+1)/2 = n by omega]
abbrev InterleavedSelections := example_6_6_3

-- 167:19-20 The sixth position of the previous interleaving is not the printed sixth value here.
theorem example_6_6_3_counterexample : mixed 5 = 0.001 ∧ mixed 5 ≠ 1.0001 ∧ mixed 6 = 1.0001 := by
  norm_num [mixed,envelope,powers]
abbrev MissingSixthTerm := example_6_6_3_counterexample

def omitted (n : ℕ) : ℝ := if n < 5 then mixed n else mixed (n+1)

-- 167:15-20 If the sixth term alone is deleted, no later choice can supply the missing thousandth.
theorem example_6_6_3_omission :
    (∀ i < 5, omitted i = mixed i) ∧ omitted 5 = 1.0001 ∧
    ¬Subsequence (powers (1/10)) omitted := by
  refine ⟨fun i hi => if_pos hi,by norm_num [omitted,mixed,envelope,powers],?_⟩
  rintro ⟨f,_,p⟩
  have h : omitted (f 2) = 0.001 := by rw [← p]; norm_num [powers]
  let i := if f 2 < 5 then f 2 else f 2+1
  have ne : i ≠ 5 := by unfold i; split <;> omega
  have m : mixed i = 0.001 := by
    by_cases b : f 2 < 5 <;> simpa [omitted,i,b] using h
  unfold mixed at m
  split at m
  · linarith [outsideOne (i/2)]
  · rename_i odd
    have d : StrictAnti (powers (1/10)) :=
      strictAnti_nat_of_succ_lt (DecreasingPositivePowers _ (by norm_num) (by norm_num)).1
    have k : i/2 = 2 := d.injective (m.trans (by norm_num [powers]))
    omega
abbrev DeletedThousandthObstruction := example_6_6_3_omission

-- 166:22-26 No third real point can recur: one parity recurs on every tail at every tolerance.
theorem p166_l22 (x : ℝ) : LimitPoint mixed x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    by_contra! k
    have p : ¬LimitPoint (powers (1/10)) x := mt (UniqueLimitPoint _ _ MixedComponentLimits.1 x).mp k.1
    have q : ¬LimitPoint envelope x := mt (UniqueLimitPoint _ _ MixedComponentLimits.2 x).mp k.2
    rw [RecurrenceCriterion] at p q
    push Not at p q
    obtain ⟨e,he,N,b⟩ := p
    obtain ⟨d,hd,M,c⟩ := q
    obtain ⟨i,hi,t⟩ := (h _ (lt_min he hd)).2 (2*(N+M))
    unfold mixed at t
    split at t
    · exact (c (i/2) (by omega)).not_ge (t.trans (min_le_right _ _))
    · exact (b (i/2) (by omega)).not_ge (t.trans (min_le_left _ _))
  · rintro (rfl|rfl)
    · exact (SomeSelection _ _).mpr ⟨_,InterleavedSelections.2,MixedComponentLimits.1⟩
    · exact (SomeSelection _ _).mpr ⟨_,InterleavedSelections.1,MixedComponentLimits.2⟩
abbrev MixedPoints := p166_l22

-- 166:24-26 The limiting extrema are zero and one, so the interleaving cannot converge.
theorem p166_l24 : LowerLimit mixed = 0 ∧ UpperLimit mixed = 1 ∧ Diverges mixed := by
  have b : RealBounded mixed := by
    refine ⟨2,by norm_num,fun i => ?_⟩
    have l := outsideOne (i/2)
    have u := envelopeDown (Nat.zero_le (i/2))
    unfold envelope at u l
    have e : powers (1/10) 0 = 0.1 := by norm_num [powers]
    unfold mixed envelope
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  obtain ⟨⟨l,L⟩,⟨u,U⟩⟩ := BoundedFiniteLimits _ b
  have a := (MixedPoints l).mp ((FiniteEndpointPoints _ _).2 L.symm)
  have c := (MixedPoints u).mp ((FiniteEndpointPoints _ _).1 U.symm)
  have lo := (LimitPointBounds _ _ ((MixedPoints 0).mpr (.inl rfl))).1
  have hi := (LimitPointBounds _ _ ((MixedPoints 1).mpr (.inr rfl))).2
  have ll : l ≤ 0 := EReal.coe_le_coe_iff.mp (L.le.trans lo)
  have uu : 1 ≤ u := EReal.coe_le_coe_iff.mp (hi.trans U.ge)
  have l0 : l = 0 := a.resolve_right (by linarith)
  have u1 : u = 1 := c.resolve_left (by linarith)
  subst l u
  refine ⟨L.symm,U.symm,?_⟩
  rintro ⟨x,t⟩
  obtain ⟨p,q⟩ := (EqualEnvelopes _ _).mp t
  exact one_ne_zero (EReal.coe_injective (U.trans (p.trans (q.symm.trans L.symm))))
abbrev MixedExtremes := p166_l24

-- 169:17-20 Every tail of an unbounded stream contains terms of arbitrarily large magnitude.
theorem exercise_6_6_3_candidates (a : Stream) (h : ¬RealBounded a) (j prev : ℕ) :
    ∃ n, prev < n ∧ (j:ℝ) ≤ |a n| := by
  by_contra! k
  obtain ⟨M,b⟩ := restoreBound (fun i => |a i|) (prev+1) (j:ℝ) (fun i hi => (k i hi).le)
  exact h ⟨max 1 M,lt_max_of_lt_left one_pos,fun i =>
    (b (mem_range_self i)).trans (le_max_right _ _)⟩
abbrev EscapeCandidates := exercise_6_6_3_candidates

open Classical in
def escapes (a : Stream) (h : ¬RealBounded a) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.find (EscapeCandidates a h (j+1) (escapes a h j))

-- 169:17-20 The first minimum is zero and each next minimum clears the new size and index thresholds.
theorem exercise_6_6_3_hint (a : Stream) (h : ¬RealBounded a) :
    IsLeast {n | (0:ℝ) ≤ |a n|} (escapes a h 0) ∧
    ∀ j, IsLeast {n | escapes a h j < n ∧ ((j+1:ℕ):ℝ) ≤ |a n|} (escapes a h (j+1)) := by
  classical
  refine ⟨⟨show 0 ≤ |a 0| from abs_nonneg _,fun _ _ => Nat.zero_le _⟩,fun j => ?_⟩
  rw [escapes]
  exact ⟨Nat.find_spec _,fun _ q => Nat.find_min' _ q⟩
abbrev LeastEscapes := exercise_6_6_3_hint

-- 169:17-20 For the unbounded zero-based counts the first selected term is zero and has no inverse.
theorem exercise_6_6_3_counterexample :
    ∃ a : Stream, ∃ h : ¬RealBounded a, a (escapes a h 0) = 0 ∧
      ¬∃ y : ℝ, a (escapes a h 0) * y = 1 := by
  have h : ¬RealBounded (fun i => (i:ℝ)) := by
    rintro ⟨M,_,b⟩
    obtain ⟨i,p⟩ := exists_nat_gt M
    exact p.not_ge ((le_abs_self _).trans (b i))
  exact ⟨_,h,by simp [escapes]⟩
abbrev InitialZeroEscape := exercise_6_6_3_counterexample

-- 169:12-20 Drop the zeroth choice to get a zero-based subsequence with every reciprocal defined.
theorem exercise_6_6_3 (a : Stream) (h : ¬RealBounded a) :
    ∃ b, Subsequence b a ∧ (∀ i, b i ≠ 0) ∧ Approaches (fun i => 1 / b i) 0 := by
  let f := escapes a h
  have H := (LeastEscapes a h).2
  have m : StrictMono f := strictMono_nat_of_lt_succ fun j => (H j).1.1
  let b (i : ℕ) := a (f (i+1))
  have B (i : ℕ) : (i:ℝ)+1 ≤ |b i| := by simpa [b,f] using (H i).1.2
  have p (i) : 0 < |b i| := lt_of_lt_of_le (by positivity) (B i)
  refine ⟨b,⟨fun i => f (i+1),fun _ _ q => m (Nat.succ_lt_succ q),fun _ => rfl⟩,
    fun i => abs_pos.mp (p i),(ZeroTest _).mpr ?_⟩
  refine Squeeze (fun _ => 0) _ unitFrac 0 (fun i => ⟨abs_nonneg _,?_⟩)
    (ConstantLimit 0) UnitFractionLimit
  rw [abs_div,abs_one]
  exact one_div_le_one_div_of_le (by positivity) (B i)
abbrev ReciprocalSelection := exercise_6_6_3

end Tao.Analysis1.Chapter06
