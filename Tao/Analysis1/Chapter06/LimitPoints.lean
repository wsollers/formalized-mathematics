import Tao.Analysis1.Chapter06.Extrema
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
namespace Tao.Analysis1.Chapter06
open Filter Set
open scoped Topology

-- 156:48-157:6 Adherence at a positive tolerance requires one successful index.
def definition_6_4_1_once (a : Stream) (x e : ℝ) :=
  0 < e ∧ ∃ n, |a n - x| ≤ e
abbrev Adherent := definition_6_4_1_once

-- 157:6-9 Continual adherence requires a successful index on each tail.
def definition_6_4_1_often (a : Stream) (x e : ℝ) :=
  0 < e ∧ ∀ N, ∃ n ≥ N, |a n - x| ≤ e
abbrev Continually := definition_6_4_1_often

-- 157:6-9 The same budget gives one hit on each shifted stream.
theorem definition_6_4_1_shift (a : Stream) (x e : ℝ) :
    Continually a x e ↔ ∀ N, Adherent (fun n => a (n+N)) x e := by
  constructor
  · rintro ⟨p,h⟩ N
    obtain ⟨n,hn,t⟩ := h N
    exact ⟨p,n-N,by simpa [Nat.sub_add_cancel hn] using t⟩
  · intro h
    refine ⟨(h 0).1,fun N => ?_⟩
    obtain ⟨n,t⟩ := (h N).2
    exact ⟨n+N,Nat.le_add_left N n,t⟩
abbrev AdherentOnEveryTail := definition_6_4_1_shift

-- 157:9-13 Limit points in the initial definition are real, not infinite.
def definition_6_4_1 (a : Stream) (x : ℝ) := ∀ e, 0 < e → Continually a x e
abbrev LimitPoint := definition_6_4_1

-- 157:16-19 The tolerance and the requested starting index precede the witness index.
theorem p157_l16 (a : Stream) (x : ℝ) :
    LimitPoint a x ↔ ∀ e : ℝ, 0 < e → ∀ N, ∃ n ≥ N, |a n-x| ≤ e :=
  ⟨fun h e p => (h e p).2,fun h e p => ⟨p,h e p⟩⟩
abbrev RecurrenceCriterion := p157_l16

-- 157:19-31 Uniform closeness implies adherence; eventual closeness implies continual adherence.
theorem p157_l19 (a : Stream) (x e : ℝ) :
    (AllCloseTo a x e → Adherent a x e) ∧ (TailCloseTo a x e → Continually a x e) := by
  refine ⟨fun h => ⟨h.1,0,h.2 0⟩,?_⟩
  rintro ⟨p,M,h⟩
  exact ⟨p,fun N => ⟨max N M,le_max_left _ _,h _ (le_max_right _ _)⟩⟩
abbrev ClosenessImpliesAdherence := p157_l19

-- 164:18-18 Intersect a convergent tail with a recurrent ball of radius one third of the separation.
theorem exercise_6_4_1 (a : Stream) (c : ℝ) (h : Approaches a c) :
    LimitPoint a c ∧ ∀ x, LimitPoint a x → x = c := by
  refine ⟨fun e p => (ClosenessImpliesAdherence _ _ _).2 ((AllTailBudgets _ _).mp h e p),?_⟩
  intro x hx
  by_contra b
  have p : 0 < |x-c| := abs_pos.mpr (sub_ne_zero.mpr b)
  have q : 0 < |x-c|/3 := by positivity
  obtain ⟨N,H⟩ := (WeakLimitCriterion _ _).mp h _ q
  obtain ⟨n,hn,w⟩ := (hx _ q).2 N
  rw [abs_sub_comm] at w
  linarith [abs_sub_le x (a n) c,H n hn]
abbrev RecurrenceAtLimit := exercise_6_4_1

-- 158:15-21 The limit of a convergent stream is its sole limit point.
theorem proposition_6_4_5 (a : Stream) (c : ℝ) (h : Approaches a c) :
    ∀ x, LimitPoint a x ↔ x = c := by
  intro x
  exact ⟨(RecurrenceAtLimit a c h).2 x,fun e => e.symm ▸ (RecurrenceAtLimit a c h).1⟩
abbrev UniqueLimitPoint := proposition_6_4_5

-- 157:35-42 Eight tenths is close only to the first nines truncation at budget one tenth.
theorem example_6_4_3_first : Adherent ninesR 0.8 0.1 ∧
    (∀ i ≥ 1, 0.1 < |ninesR i - 0.8|) ∧ ¬Continually ninesR 0.8 0.1 ∧
    ¬LimitPoint ninesR 0.8 := by
  have b (i : ℕ) (hi : i ≥ 1) : 0.1 < |ninesR i - 0.8| := by
    have q : (1/10:ℝ)^(i+1) ≤ (1/10:ℝ)^2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    unfold ninesR
    linarith
  have k : ¬Continually ninesR 0.8 0.1 := by
    intro h
    obtain ⟨i,hi,p⟩ := h.2 1
    exact (b i hi).not_ge p
  exact ⟨⟨by norm_num,0,by norm_num [ninesR]⟩,b,k,fun h => k (h _ (by norm_num))⟩
abbrev SingleDecimalHit := example_6_4_3_first

-- 157:42-47 One adheres at a tenth and recurs at every positive tolerance.
theorem example_6_4_3_one : Adherent ninesR 1 0.1 ∧ Continually ninesR 1 0.1 ∧ LimitPoint ninesR 1 :=
  ⟨(ClosenessImpliesAdherence _ _ _).1 NinesBudgets.1,
    (RecurrenceAtLimit _ _ NinesLimit).1 _ (by norm_num),(RecurrenceAtLimit _ _ NinesLimit).1⟩
abbrev RecurrentDecimalEndpoint := example_6_4_3_one

-- 158:24-36 Each upper envelope entry includes the term at the cutoff.
def definition_6_4_6_upper (a : Stream) (N : ℕ) := ⨆ n ≥ N, lifted a n
abbrev TailSup := definition_6_4_6_upper

-- 158:36-42 Limit superior is the infimum of the upper envelope.
def definition_6_4_6_sup (a : Stream) := ⨅ N, TailSup a N
abbrev UpperLimit := definition_6_4_6_sup

-- 158:43-46 Each lower envelope entry is the infimum on a closed tail.
def definition_6_4_6_lower (a : Stream) (N : ℕ) := ⨅ n ≥ N, lifted a n
abbrev TailInf := definition_6_4_6_lower

-- 158:47-55 Limit inferior is the supremum of the lower envelope.
def definition_6_4_6_inf (a : Stream) := ⨆ N, TailInf a N
abbrev LowerLimit := definition_6_4_6_inf

-- 158:36-55 Both constructions agree with Mathlib at the atTop filter on embedded values.
theorem definition_6_4_6_filter (a : Stream) :
    UpperLimit a = limsup (lifted a) atTop ∧ LowerLimit a = liminf (lifted a) atTop :=
  ⟨limsup_eq_iInf_iSup_of_nat.symm,liminf_eq_iSup_iInf_of_nat.symm⟩
abbrev EnvelopeBridge := definition_6_4_6_filter

variable {a : Stream} {N n : ℕ} {y : EReal}

theorem tailUpper (h : N ≤ n) : lifted a n ≤ TailSup a N :=
  le_iSup_of_le n (le_iSup_of_le h le_rfl)
theorem tailLower (h : N ≤ n) : TailInf a N ≤ lifted a n :=
  iInf_le_of_le n (iInf_le_of_le h le_rfl)
theorem upperBound (h : ∀ i ≥ N, lifted a i ≤ y) : TailSup a N ≤ y :=
  iSup_le fun i => iSup_le (h i)
theorem lowerBound (h : ∀ i ≥ N, y ≤ lifted a i) : y ≤ TailInf a N :=
  le_iInf fun i => le_iInf (h i)
theorem aboveInf (a : Stream) (N : ℕ) : UpperLimit a ≤ TailSup a N := iInf_le _ N
theorem belowSup (a : Stream) (N : ℕ) : TailInf a N ≤ LowerLimit a := le_iSup _ N

-- 160:23-37 Deleting entries moves the envelopes monotonically toward their limiting positions.
theorem p160_l23 (a : Stream) : Antitone (TailSup a) ∧ Monotone (TailInf a) ∧
    Tendsto (TailSup a) atTop (𝓝 (UpperLimit a)) ∧ Tendsto (TailInf a) atTop (𝓝 (LowerLimit a)) := by
  have u : Antitone (TailSup a) := fun _ _ h => upperBound fun _ hi => tailUpper (h.trans hi)
  have l : Monotone (TailInf a) := fun _ _ h => lowerBound fun _ hi => tailLower (h.trans hi)
  exact ⟨u,l,tendsto_atTop_iInf u,tendsto_atTop_iSup l⟩
abbrev MovingEnvelopes := p160_l23

-- 160:44-48 Every strict outer threshold eventually bounds the entire tail strictly.
theorem proposition_6_4_12_a (a : Stream) :
    (∀ x > UpperLimit a, ∃ N, ∀ n ≥ N, lifted a n < x) ∧
    (∀ y < LowerLimit a, ∃ N, ∀ n ≥ N, y < lifted a n) := by
  constructor
  · intro x hx
    obtain ⟨N,h⟩ := iInf_lt_iff.mp (show (⨅ N, TailSup a N) < x from hx)
    exact ⟨N,fun n hn => (tailUpper hn).trans_lt h⟩
  · intro y hy
    obtain ⟨N,h⟩ := lt_iSup_iff.mp (show y < ⨆ N, TailInf a N from hy)
    exact ⟨N,fun n hn => h.trans_le (tailLower hn)⟩
abbrev EventualOuterBounds := proposition_6_4_12_a

-- 161:4-9 Every strict inner threshold is crossed in the appropriate direction arbitrarily late.
theorem proposition_6_4_12_b (a : Stream) :
    (∀ x < UpperLimit a, ∀ N, ∃ n ≥ N, x < lifted a n) ∧
    (∀ y > LowerLimit a, ∀ N, ∃ n ≥ N, lifted a n < y) := by
  constructor
  · intro x hx N
    by_contra! h
    exact hx.not_ge ((aboveInf a N).trans (upperBound h))
  · intro y hy N
    by_contra! h
    exact hy.not_ge ((lowerBound h).trans (belowSup a N))
abbrev RepeatedCrossings := proposition_6_4_12_b

-- 164:21-22 Two arbitrary tails intersect at the larger initial index.
theorem exercise_6_4_3_hint (a : Stream) (i j : ℕ) : TailInf a i ≤ TailSup a j :=
  (tailLower (le_max_left i j)).trans (tailUpper (le_max_right i j))
abbrev OverlappingTails := exercise_6_4_3_hint

-- 164:21-22 Compare every lower envelope term with every upper term, then take extrema.
theorem exercise_6_4_3_c (a : Stream) :
    SeqInf a ≤ LowerLimit a ∧ LowerLimit a ≤ UpperLimit a ∧ UpperLimit a ≤ SeqSup a :=
  ⟨(lowerBound (fun i _ => (SequenceLowerProperty a).1 i)).trans (belowSup a 0),
    iSup_le (fun i => le_iInf (OverlappingTails a i)),
    (aboveInf a 0).trans (upperBound (fun i _ => (SequenceUpperProperty a).1 i))⟩
abbrev BoundsByIntersection := exercise_6_4_3_c

-- 161:10-12 The limiting extrema are ordered inside the global extrema.
theorem proposition_6_4_12_c (a : Stream) :
    SeqInf a ≤ LowerLimit a ∧ LowerLimit a ≤ UpperLimit a ∧ UpperLimit a ≤ SeqSup a :=
  BoundsByIntersection a
abbrev EnvelopeOrder := proposition_6_4_12_c

-- 164:21-22 A real separator outside the limiting interval contradicts recurrence.
theorem exercise_6_4_3_d (a : Stream) (x : ℝ) (hx : LimitPoint a x) :
    LowerLimit a ≤ x ∧ (x:EReal) ≤ UpperLimit a := by
  constructor
  · by_contra! h
    obtain ⟨y,p,q⟩ := EReal.exists_between_coe_real h
    obtain ⟨N,b⟩ := (EventualOuterBounds a).2 _ q
    obtain ⟨n,hn,t⟩ := (hx _ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp p))).2 N
    have l : y < a n := EReal.coe_lt_coe_iff.mp (b n hn)
    linarith [(abs_le.mp t).2]
  · by_contra! h
    obtain ⟨y,p,q⟩ := EReal.exists_between_coe_real h
    obtain ⟨N,b⟩ := (EventualOuterBounds a).1 _ p
    obtain ⟨n,hn,t⟩ := (hx _ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp q))).2 N
    have l : a n < y := EReal.coe_lt_coe_iff.mp (b n hn)
    linarith [(abs_le.mp t).1]
abbrev ExcludeOutsidePoints := exercise_6_4_3_d

-- 161:13-14 Every finite limit point lies between limit inferior and limit superior.
theorem proposition_6_4_12_d (a : Stream) (x : ℝ) :
    LimitPoint a x → LowerLimit a ≤ x ∧ (x:EReal) ≤ UpperLimit a := ExcludeOutsidePoints a x
abbrev LimitPointBounds := proposition_6_4_12_d

-- 164:21-22 Intersect the eventual outer bound with arbitrarily late inner crossings.
theorem exercise_6_4_3_e (a : Stream) (x : ℝ) :
    (UpperLimit a = x → LimitPoint a x) ∧ (LowerLimit a = x → LimitPoint a x) := by
  constructor
  · intro h e p
    refine ⟨p,fun N => ?_⟩
    obtain ⟨K,b⟩ := (EventualOuterBounds a).1 ((x+e:ℝ):EReal)
      (by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨i,hi,q⟩ := (RepeatedCrossings a).1 ((x-e:ℝ):EReal)
      (by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)) (max N K)
    have l : x-e < a i := EReal.coe_lt_coe_iff.mp q
    have u : a i < x+e := EReal.coe_lt_coe_iff.mp (b i (le_of_max_le_right hi))
    exact ⟨i,le_of_max_le_left hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · intro h e p
    refine ⟨p,fun N => ?_⟩
    obtain ⟨K,b⟩ := (EventualOuterBounds a).2 ((x-e:ℝ):EReal)
      (by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨i,hi,q⟩ := (RepeatedCrossings a).2 ((x+e:ℝ):EReal)
      (by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)) (max N K)
    have u : a i < x+e := EReal.coe_lt_coe_iff.mp q
    have l : x-e < a i := EReal.coe_lt_coe_iff.mp (b i (le_of_max_le_right hi))
    exact ⟨i,le_of_max_le_left hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩
abbrev RecurrentEndpoints := exercise_6_4_3_e

-- 161:15-18 Each finite endpoint separately is a limit point.
theorem proposition_6_4_12_e (a : Stream) (x : ℝ) :
    (UpperLimit a = x → LimitPoint a x) ∧ (LowerLimit a = x → LimitPoint a x) :=
  RecurrentEndpoints a x
abbrev FiniteEndpointPoints := proposition_6_4_12_e

-- 164:21-22 Use the filter characterizations on the complete extended order and reflect real convergence.
theorem exercise_6_4_3_f (a : Stream) (x : ℝ) :
    Approaches a x ↔ UpperLimit a = x ∧ LowerLimit a = x := by
  rw [(EnvelopeBridge a).1,(EnvelopeBridge a).2]
  constructor
  · intro h
    have t : Tendsto (lifted a) atTop (𝓝 (x:EReal)) := EReal.tendsto_coe.mpr h
    exact ⟨t.limsup_eq,t.liminf_eq⟩
  · exact fun h => EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup h.2 h.1)
abbrev EqualEnvelopesProof := exercise_6_4_3_f

-- 161:19-23 Convergence to a given real is equivalent to equality of both limits with that real.
theorem proposition_6_4_12_f (a : Stream) (x : ℝ) :
    Approaches a x ↔ UpperLimit a = x ∧ LowerLimit a = x := EqualEnvelopesProof a x
abbrev EqualEnvelopes := proposition_6_4_12_f

-- 161:50-57 When finite, the endpoints are the greatest and least limit points.
theorem p161_l50 (a : Stream) (x y : ℝ) (hx : UpperLimit a = x) (hy : LowerLimit a = y) :
    IsGreatest {c | LimitPoint a c} x ∧ IsLeast {c | LimitPoint a c} y :=
  ⟨⟨(FiniteEndpointPoints a x).1 hx,fun c hc =>
    EReal.coe_le_coe_iff.mp ((LimitPointBounds a c hc).2.trans hx.le)⟩,
   ⟨(FiniteEndpointPoints a y).2 hy,fun c hc =>
    EReal.coe_le_coe_iff.mp (hy.ge.trans (LimitPointBounds a c hc).1)⟩⟩
abbrev ExtremeFinitePoints := p161_l50

-- 161:53-57 Equality of the endpoints tests convergence only with the finiteness qualification.
theorem p161_l54 (a : Stream) :
    Converges a ↔ UpperLimit a = LowerLimit a ∧ FinitePoint (UpperLimit a) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,l⟩ := (EqualEnvelopes a x).mp h
    exact ⟨u.trans l.symm,x,u.symm⟩
  · rintro ⟨h,x,u⟩
    exact ⟨x,(EqualEnvelopes a x).mpr ⟨u.symm,h.symm.trans u.symm⟩⟩
abbrev CoincidentFiniteEndpoints := p161_l54

-- 164:19-20 Translating the argument by k preserves and reflects recurrence.
theorem exercise_6_4_2_points (a : Stream) (k : ℕ) (x : ℝ) :
    LimitPoint (fun n => a (n+k)) x ↔ LimitPoint a x := by
  rw [RecurrenceCriterion,RecurrenceCriterion]
  constructor
  · intro h e p N
    obtain ⟨i,hi,H⟩ := h e p N
    exact ⟨i+k,by omega,H⟩
  · intro h e p N
    obtain ⟨i,hi,H⟩ := h e p (N+k)
    exact ⟨i-k,by omega,by simpa [Nat.sub_add_cancel (show k ≤ i by omega)] using H⟩
abbrev ShiftPoints := exercise_6_4_2_points

-- 164:19-20 Both limiting extrema are invariant under translation by any natural offset.
theorem exercise_6_4_2_limits (a : Stream) (k : ℕ) :
    UpperLimit (fun n => a (n+k)) = UpperLimit a ∧
    LowerLimit (fun n => a (n+k)) = LowerLimit a := by
  simp only [(EnvelopeBridge _).1,(EnvelopeBridge _).2]
  exact ⟨limsup_nat_add (lifted a) k,liminf_nat_add (lifted a) k⟩
abbrev ShiftEnvelopes := exercise_6_4_2_limits

-- 164:19-20 Restricting the original integer domain preserves all three notions.
theorem exercise_6_4_2_restrict (m m' : ℤ) (h : m ≤ m') (a : RealFrom m) :
    let b := offsets m' (fun i => a ⟨i.val,h.trans i.property⟩)
    (∀ x, LimitPoint b x ↔ LimitPoint (offsets m a) x) ∧
    UpperLimit b = UpperLimit (offsets m a) ∧ LowerLimit b = LowerLimit (offsets m a) := by
  intro b
  have e : b = fun n => offsets m a (n+(m'-m).toNat) := by
    funext n
    apply congrArg a
    apply Subtype.ext
    change m'+n = m + ((n+(m'-m).toNat : ℕ):ℤ)
    omega
  rw [e]
  exact ⟨ShiftPoints _ _,ShiftEnvelopes _ _⟩
abbrev RestrictPointsAndLimits := exercise_6_4_2_restrict

-- 160:20-22 Removing a finite prefix does not affect either limiting extremum.
theorem remark_6_4_11 (a : Stream) (k : ℕ) :
    UpperLimit (fun n => a (n+k)) = UpperLimit a ∧
    LowerLimit (fun n => a (n+k)) = LowerLimit a := ShiftEnvelopes a k
abbrev IgnoreInitialExtrema := remark_6_4_11

end Tao.Analysis1.Chapter06
