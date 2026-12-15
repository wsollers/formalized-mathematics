import Tao.Analysis1.Chapter06.LimitPoints

noncomputable section
namespace Tao.Analysis1.Chapter06
open Filter
open scoped Topology

def swing (b : Stream) (i : ℕ) := alternating i * b i
def envelope (i : ℕ) := 1 + powers (1/10) i
def decimalSwing := swing envelope
def firstEven (N : ℕ) := 2*((N+1)/2)
def firstOdd (N : ℕ) := 2*(N/2)+1

theorem evenSwing (b : Stream) (i : ℕ) : swing b (2*i) = b (2*i) := by
  norm_num [swing,alternating,pow_mul]
theorem oddSwing (b : Stream) (i : ℕ) : swing b (2*i+1) = -b (2*i+1) := by
  norm_num [swing,alternating,pow_succ,pow_mul]

theorem swingTails (b : Stream) (hb : ∀ i, 0 ≤ b i) (d : Antitone b) (N : ℕ) :
    TailSup (swing b) N = (b (firstEven N):EReal) ∧
    TailInf (swing b) N = ((-b (firstOdd N):ℝ):EReal) := by
  have he : N ≤ firstEven N := by unfold firstEven; omega
  have ho : N ≤ firstOdd N := by unfold firstOdd; omega
  constructor
  · apply le_antisymm
    · refine upperBound fun i hi => EReal.coe_le_coe_iff.mpr ?_
      change swing b i ≤ b (firstEven N)
      rcases parityCases i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [evenSwing]; exact d (by unfold firstEven; omega)
      · rw [oddSwing]; exact (neg_nonpos.mpr (hb _)).trans (hb _)
    · have h := tailUpper (a := swing b) he
      simpa only [lifted,firstEven,evenSwing] using h
  · apply le_antisymm
    · have h := tailLower (a := swing b) ho
      simpa only [lifted,firstOdd,oddSwing] using h
    · refine lowerBound fun i hi => EReal.coe_le_coe_iff.mpr ?_
      change -b (firstOdd N) ≤ swing b i
      rcases parityCases i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [evenSwing]; exact (neg_nonpos.mpr (hb _)).trans (hb _)
      · rw [oddSwing]; exact neg_le_neg (d (by unfold firstOdd; omega))

theorem swingEnds (b : Stream) (hb : ∀ i, 0 ≤ b i) (d : Antitone b) (x : ℝ)
    (h : Approaches b x) : UpperLimit (swing b) = x ∧ LowerLimit (swing b) = ((-x:ℝ):EReal) := by
  have ev : Tendsto firstEven atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by change i ≤ 2*((i+1)/2); omega) tendsto_id
  have od : Tendsto firstOdd atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by change i ≤ 2*(i/2)+1; omega) tendsto_id
  obtain ⟨_,_,u,l⟩ := MovingEnvelopes (swing b)
  have U : TailSup (swing b) = fun i => (b (firstEven i):EReal) :=
    funext fun i => (swingTails b hb d i).1
  have L : TailInf (swing b) = fun i => ((-b (firstOdd i):ℝ):EReal) :=
    funext fun i => (swingTails b hb d i).2
  rw [U] at u
  rw [L] at l
  exact ⟨tendsto_nhds_unique u (EReal.tendsto_coe.mpr (Tendsto.comp h ev)),
    tendsto_nhds_unique l (EReal.tendsto_coe.mpr (Tendsto.neg (Tendsto.comp h od)))⟩

theorem outsideOne (i : ℕ) : 1 < envelope i := lt_add_of_pos_right _ (pow_pos (by norm_num) _)
theorem envelopeDown : Antitone envelope := by
  apply antitone_nat_of_succ_le
  intro i
  unfold envelope
  exact add_le_add le_rfl ((DecreasingPositivePowers (1/10) (by norm_num) (by norm_num)).1 i).le
theorem envelopePositive (i : ℕ) : 0 ≤ envelope i := zero_le_one.trans (outsideOne i).le

theorem envelopeLimit : Approaches envelope 1 := by
  have t := theorem_6_1_19_a (a := fun _ => 1) (x := 1) tendsto_const_nhds
    (GeometricLimit (1/10) (by norm_num) (by norm_num))
  unfold envelope
  simpa [powers] using t

-- 156:40-43 The two parity classes approach opposite signs.
theorem p156_l40 :
    Approaches (fun i => decimalSwing (2*i)) 1 ∧
    Approaches (fun i => decimalSwing (2*i+1)) (-1) := by
  have e : StrictMono (fun i : ℕ => 2*i) := by intro i j h; dsimp; omega
  have o : StrictMono (fun i : ℕ => 2*i+1) := by intro i j h; dsimp; omega
  simp only [decimalSwing,evenSwing,oddSwing]
  have he := Tendsto.comp (g := envelope) envelopeLimit e.tendsto_atTop
  have ho := Tendsto.comp (g := envelope) envelopeLimit o.tendsto_atTop
  exact ⟨he,ho.neg⟩
abbrev OppositeParityLimits := p156_l40

-- 159:4-17 Every upper (lower) tail value is attained at its first positive (negative) term.
theorem example_6_4_7_tails (N : ℕ) :
    TailSup decimalSwing N = (envelope (firstEven N):EReal) ∧
    TailInf decimalSwing N = ((-envelope (firstOdd N):ℝ):EReal) :=
  swingTails _ envelopePositive envelopeDown N
abbrev DecimalSwingTails := example_6_4_7_tails

-- 159:11-19 The limiting extrema are one and negative one, unlike the global extrema.
theorem example_6_4_7 : UpperLimit decimalSwing = ((1:ℝ):EReal) ∧
    LowerLimit decimalSwing = ((-1:ℝ):EReal) ∧ SeqSup decimalSwing = ((1.1:ℝ):EReal) ∧
    SeqInf decimalSwing = ((-1.01:ℝ):EReal) := by
  obtain ⟨u,l⟩ := swingEnds _ envelopePositive envelopeDown _ envelopeLimit
  have s : TailSup decimalSwing 0 = SeqSup decimalSwing := by
    simp [TailSup,definition_6_4_6_upper,(IndexedExtrema decimalSwing).1]
  have t : TailInf decimalSwing 0 = SeqInf decimalSwing := by
    simp [TailInf,definition_6_4_6_lower,(IndexedExtrema decimalSwing).2]
  refine ⟨u,l,?_,?_⟩
  · rw [← s,(DecimalSwingTails 0).1]
    norm_num [firstEven,envelope,powers]
  · rw [← t,(DecimalSwingTails 0).2]
    norm_num [firstOdd,envelope,powers]
abbrev DecimalSwingLimits := example_6_4_7

-- 156:38-47 Neither sign is eventually within a half; the two limiting extrema rule out convergence.
theorem p156_l38 : ¬TailCloseTo decimalSwing 1 (1/2) ∧ ¬TailCloseTo decimalSwing (-1) (1/2) ∧
    Diverges decimalSwing := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,N,H⟩
    have q := (abs_le.mp (H (2*N+1) (by omega))).1
    rw [decimalSwing,oddSwing] at q
    linarith [outsideOne (2*N+1)]
  · rintro ⟨_,N,H⟩
    have q := (abs_le.mp (H (2*N) (by omega))).2
    rw [decimalSwing,evenSwing] at q
    linarith [outsideOne (2*N)]
  · rintro ⟨x,hx⟩
    obtain ⟨u,l⟩ := (EqualEnvelopes _ _).mp hx
    have e := EReal.coe_injective
      (DecimalSwingLimits.1.symm.trans (u.trans (l.symm.trans DecimalSwingLimits.2.1)))
    norm_num at e
abbrev NoEventualHalf := p156_l38

-- 157:48-158:13 Both signs are recurrent; recurrence at one tenth need not mean eventual closeness.
theorem example_6_4_4 : Adherent decimalSwing 1 0.1 ∧ Continually decimalSwing 1 0.1 ∧
    ¬AllCloseTo decimalSwing 1 0.1 ∧ ¬TailCloseTo decimalSwing 1 0.1 ∧
    LimitPoint decimalSwing 1 ∧ LimitPoint decimalSwing (-1) := by
  have p := (FiniteEndpointPoints _ _).1 DecimalSwingLimits.1
  have c := p 0.1 (by norm_num)
  obtain ⟨n,_,h⟩ := c.2 0
  have k : ¬TailCloseTo decimalSwing 1 0.1 := by
    rintro ⟨_,N,H⟩
    exact NoEventualHalf.1 ⟨by norm_num,N,fun i hi => (H i hi).trans (by norm_num)⟩
  exact ⟨⟨c.1,n,h⟩,c,fun h => k ⟨h.1,0,fun i _ => h.2 i⟩,k,p,
    (FiniteEndpointPoints _ _).2 DecimalSwingLimits.2.1⟩
abbrev BothSignsRecur := example_6_4_4

-- 158:12-13 Zero is not even continually adherent at a tenth.
theorem example_6_4_4_zero : ¬Continually decimalSwing 0 0.1 ∧ ¬LimitPoint decimalSwing 0 := by
  have k : ¬Continually decimalSwing 0 0.1 := by
    intro h
    obtain ⟨n,_,p⟩ := h.2 0
    simp [decimalSwing,swing,alternating,abs_mul,abs_pow,abs_of_nonneg (envelopePositive n)] at p
    linarith [outsideOne n]
  exact ⟨k,fun h => k (h _ (by norm_num))⟩
abbrev NoCentralPoint := example_6_4_4_zero

-- 159:20-31 Even and odd offsets give unbounded opposite excursions on every tail.
theorem example_6_4_8_tails (N : ℕ) : TailSup signedR N = ⊤ ∧ TailInf signedR N = ⊥ := by
  constructor
  · by_contra h
    obtain ⟨x,p,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
    obtain ⟨i,q⟩ := exists_nat_gt x
    have r : swing count (2*(i+N)) < x :=
      EReal.coe_lt_coe_iff.mp ((tailUpper (a := signedR) (N := N) (n := 2*(i+N))
        (by omega)).trans_lt p)
    rw [evenSwing,count] at r
    push_cast at r
    linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) i]
  · by_contra h
    obtain ⟨x,_,p⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
    obtain ⟨i,q⟩ := exists_nat_gt (-x)
    have r : x < swing count (2*(i+N)+1) :=
      EReal.coe_lt_coe_iff.mp (p.trans_le (tailLower (a := signedR) (N := N)
        (n := 2*(i+N)+1) (by omega)))
    rw [oddSwing,count] at r
    push_cast at r
    linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) i]
abbrev SignedCountTails := example_6_4_8_tails

-- 159:26-31 The constant infinite envelopes have opposite infinite limits.
theorem example_6_4_8 : UpperLimit signedR = ⊤ ∧ LowerLimit signedR = ⊥ :=
  ⟨top_unique (le_iInf fun i => (SignedCountTails i).1.ge),
    bot_unique (iSup_le fun i => (SignedCountTails i).2.le)⟩
abbrev SignedCountLimits := example_6_4_8

theorem fracPos (i) : 0 < unitFrac i := by unfold unitFrac; positivity
theorem fracDown : Antitone unitFrac := by
  intro i j h
  unfold unitFrac
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

-- 159:32-160:7 The signed reciprocal envelopes repeat the first eligible terms of each sign.
theorem example_6_4_9_tails (N : ℕ) :
    TailSup (swing unitFrac) N = (unitFrac (firstEven N):EReal) ∧
    TailInf (swing unitFrac) N = ((-unitFrac (firstOdd N):ℝ):EReal) :=
  swingTails _ (fun i => (fracPos i).le) fracDown N
abbrev AlternatingFractionTails := example_6_4_9_tails

-- 159:38-160:8 Both extrema of the signed reciprocal tails tend to zero.
theorem example_6_4_9 : UpperLimit (swing unitFrac) = 0 ∧ LowerLimit (swing unitFrac) = 0 := by
  simpa using swingEnds _ (fun i => (fracPos i).le) fracDown 0 UnitFractionLimit
abbrev AlternatingFractionLimits := example_6_4_9

-- 160:9-19 Each count tail has infinite upper bound and minimum at its first index.
theorem example_6_4_10_tails (N : ℕ) : TailSup count N = ⊤ ∧ TailInf count N = lifted count N := by
  refine ⟨top_unique (le_of_tendsto OppositeEscapes.1
    ((eventually_ge_atTop N).mono fun i hi => tailUpper hi)),le_antisymm (tailLower le_rfl) ?_⟩
  refine lowerBound fun i hi => EReal.coe_le_coe_iff.mpr ?_
  change count N ≤ count i
  unfold count
  gcongr
abbrev CountTails := example_6_4_10_tails

-- 160:15-19 Even equal infinite endpoints need not give convergence to any real.
theorem example_6_4_10 : UpperLimit count = ⊤ ∧ LowerLimit count = ⊤ ∧ Diverges count := by
  have h : TailInf count = lifted count := funext fun i => (CountTails i).2
  refine ⟨top_unique (le_iInf fun i => (CountTails i).1.ge),?_,CountsDiverge.2⟩
  rw [LowerLimit,definition_6_4_6_inf,h]
  exact SequenceCountExtrema.1
abbrev EqualInfiniteEndpoints := example_6_4_10

-- 150:33-34 The two alternating signs are both genuine real limit points.
theorem p150_l34 : LimitPoint alternating 1 ∧ LimitPoint alternating (-1) := by
  constructor
  · exact fun e p => ⟨p,fun N => ⟨2*N,by omega,by simp [alternating,pow_mul,p.le]⟩⟩
  · exact fun e p => ⟨p,fun N => ⟨2*N+1,by omega,by simp [alternating,pow_succ,pow_mul,p.le]⟩⟩
abbrev AlternatingSignPoints := p150_l34

end Tao.Analysis1.Chapter06
