import Tao.Analysis1.Chapter09.Limits

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 243:13-21 The numerator and denominator have values four and three but the divisor has a zero.
theorem example_9_3_19_parts : HasValue univ (fun x => x+2) 2 4 ∧
    HasValue univ (fun x => x+1) 2 3 ∧ (-1:ℝ)+1 = 0 := by
  refine ⟨?_,?_,by norm_num⟩
  · convert proposition_9_3_14_add (BasicValues 2 2).2 (BasicValues 2 2).1 using 1 <;> first | rfl | norm_num
  · convert proposition_9_3_14_add (BasicValues 2 1).2 (BasicValues 2 1).1 using 1 <;> first | rfl | norm_num
abbrev ShiftedLinearValues := example_9_3_19_parts

-- 243:21-27 Deleting positive one leaves the pole in the proposed domain.
theorem example_9_3_19_counterexample :
    (-1:ℝ) ∈ univ \ {(1:ℝ)} ∧ ¬∃ y : ℝ, y*((-1:ℝ)+1) = -1+2 := by norm_num
abbrev WrongPoleDeletion := example_9_3_19_counterexample

-- 243:21-27 Delete minus one; division on this domain gives four thirds.
theorem example_9_3_19_corrected :
    (∀ x ∈ univ \ {(-1:ℝ)}, x+1 ≠ 0) ∧
    HasValue (univ \ {-1}) (fun x => (x+2)/(x+1)) 2 (4/3) := by
  have a : AdherentTo (univ \ {(-1:ℝ)}) 2 := adheres (by norm_num)
  have p : ∀ x ∈ univ \ {(-1:ℝ)}, x+1 ≠ 0 := fun x m k => m.2 (show x = -1 by linarith)
  exact ⟨p,proposition_9_3_14_div (p242_l04 ShiftedLinearValues.1 diff_subset a)
    (p242_l04 ShiftedLinearValues.2.1 diff_subset a) p (by norm_num)⟩
abbrev DeleteActualPole := example_9_3_19_corrected

-- 243:28-36 Cancel only on the punctured domain; one still adheres.
theorem example_9_3_20 :
    AdherentTo (univ \ {1}) 1 ∧ (∀ x ∈ univ \ {(1:ℝ)}, x-1 ≠ 0 ∧ (x^2-1)/(x-1) = x+1) ∧
    HasValue (univ \ {1}) (fun x => (x^2-1)/(x-1)) 1 2 := by
  have k (x : ℝ) (m : x ∈ univ \ {1}) : x-1 ≠ 0 ∧ (x^2-1)/(x-1) = x+1 := by
    have p : x-1 ≠ 0 := sub_ne_zero.mpr m.2
    exact ⟨p,(div_eq_iff p).mpr (by ring)⟩
  have a := punctureAdheres 1
  refine ⟨a,k,(definition_9_3_6_iff a).mpr ?_⟩
  have t : Tendsto (fun x : ℝ => x+1) (𝓝[univ \ {1}] 1) (𝓝 2) := by
    have s := proposition_9_3_14_add (BasicValues 1 1).2 (BasicValues 1 1).1
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact valueT (p242_l04 s diff_subset a)
  exact t.congr' (eventually_mem_nhdsWithin.mono fun y m => (k y m).2.symm)
abbrev CancelAtMissingPoint := example_9_3_20

-- 243:47-57 Both displayed streams would require division of a nonzero numerator by zero.
theorem example_9_3_21_counterexample :
    ¬(∃ y : ℝ, y * (0:ℕ) = 1) ∧ ¬(∃ y : ℝ, y * (0:ℕ) = Real.sqrt 2) := by
  simp [ne_of_lt (show (0:ℝ) < Real.sqrt 2 by positivity)]
abbrev UndefinedInitialQuotients := example_9_3_21_counterexample

def irrationalFraction (i : ℕ) := Real.sqrt 2 / ((i+1:ℕ):ℝ)

-- 243:47-244:9 Start both denominators at one; both streams are nonzero with opposite indicators.
theorem example_9_3_21_corrected :
    Approaches unitFrac 0 ∧ Approaches irrationalFraction 0 ∧
    ∀ i, unitFrac i ≠ 0 ∧ irrationalFraction i ≠ 0 ∧
      RationalIndicator (unitFrac i) = 1 ∧ RationalIndicator (irrationalFraction i) = 0 := by
  refine ⟨UnitFractionLimit,?_,fun i => ?_⟩
  · have t := theorem_6_1_19_c UnitFractionLimit (Real.sqrt 2)
    unfold irrationalFraction
    simpa [unitFrac,div_eq_mul_inv] using t
  · have q : unitFrac i ∈ Qset := ⟨1/((i:ℚ)+1),by simp [unitFrac]⟩
    have r : irrationalFraction i ∉ Qset := irrational_sqrt_two.div_natCast (Nat.succ_ne_zero i)
    exact ⟨(fracPos i).ne',by unfold irrationalFraction; positivity,
      by simp [RationalIndicator,p235_l08,q],by simp [RationalIndicator,p235_l08,r]⟩
abbrev TwoFractionStreams := example_9_3_21_corrected

-- 243:37-244:11 The two constant image streams contradict a common real limit.
theorem example_9_3_21 : NoValue univ RationalIndicator 0 := by
  refine ⟨adheres (mem_univ _),?_⟩
  rintro ⟨L,h⟩
  obtain ⟨s,t,k⟩ := TwoFractionStreams
  have r := remark_9_3_10 h _ (fun _ => mem_univ _) s
  have i := remark_9_3_10 h _ (fun _ => mem_univ _) t
  rw [show RationalIndicator ∘ unitFrac = fun _ => 1 from funext fun n => (k n).2.2.1] at r
  rw [show RationalIndicator ∘ irrationalFraction = fun _ => 0 from funext fun n => (k n).2.2.2] at i
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds r).trans
    (tendsto_nhds_unique i tendsto_const_nhds))
abbrev RationalIndicatorDiverges := example_9_3_21

-- 244:16-18 Take the extended limsup within the prescribed set.
def exercise_9_3_4_upper (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) (_ : AdherentTo E x) :=
  limsup (Real.toEReal ∘ f) (𝓝[E] x)
abbrev UpperValue := exercise_9_3_4_upper

-- 244:16-18 Take the extended liminf within the prescribed set.
def exercise_9_3_4_lower (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) (_ : AdherentTo E x) :=
  liminf (Real.toEReal ∘ f) (𝓝[E] x)
abbrev LowerValue := exercise_9_3_4_lower

theorem trimSequence {E : Set ℝ} {x : ℝ} {u : Stream} {v : ℝ → EReal} {L : EReal}
    (t : Tendsto u atTop (𝓝[E] x)) (s : Tendsto (v ∘ u) atTop (𝓝 L)) :
    ∃ a : Stream, (∀ i, a i ∈ E) ∧ Approaches a x ∧ Tendsto (v ∘ a) atTop (𝓝 L) := by
  obtain ⟨w,m⟩ := tendsto_nhdsWithin_iff.mp t
  obtain ⟨N,p⟩ := eventually_atTop.1 m
  exact ⟨fun i => u (i+N),fun i => p _ (Nat.le_add_left _ _),
    (tendsto_add_atTop_iff_nat N).mpr w,(tendsto_add_atTop_iff_nat N).mpr s⟩

-- 244:16-18 The functional limsup is the greatest sequential limsup, including infinite values.
theorem exercise_9_3_4_challenge_upper (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) (h : AdherentTo E x) :
    IsGreatest {L | ∃ a : Stream, (∀ i, a i ∈ E) ∧ Approaches a x ∧ UpperLimit (f ∘ a) = L}
      (UpperValue E f x h) := by
  haveI : NeBot (𝓝[E] x) := mem_closure_iff_nhdsWithin_neBot.mp ((AdherenceBridge _ _).mp h)
  obtain ⟨u,s,t⟩ := exists_seq_tendsto_limsup (u := Real.toEReal ∘ f) (f := 𝓝[E] x)
  obtain ⟨a,m,w,k⟩ := trimSequence t s
  refine ⟨⟨a,m,w,(EnvelopeBridge _).1.trans k.limsup_eq⟩,?_⟩
  rintro _ ⟨b,n,p,rfl⟩
  rw [(EnvelopeBridge _).1]
  exact (seqWithin n p).limsup_comp_le_limsup (u := Real.toEReal ∘ f)
abbrev GreatestStreamUpperValue := exercise_9_3_4_challenge_upper

-- 244:16-18 The functional liminf is the least sequential liminf, attained after trimming a prefix.
theorem exercise_9_3_4_challenge_lower (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) (h : AdherentTo E x) :
    IsLeast {L | ∃ a : Stream, (∀ i, a i ∈ E) ∧ Approaches a x ∧ LowerLimit (f ∘ a) = L}
      (LowerValue E f x h) := by
  haveI : NeBot (𝓝[E] x) := mem_closure_iff_nhdsWithin_neBot.mp ((AdherenceBridge _ _).mp h)
  obtain ⟨u,s,t⟩ := exists_seq_tendsto_liminf (u := Real.toEReal ∘ f) (f := 𝓝[E] x)
  obtain ⟨a,m,w,k⟩ := trimSequence t s
  refine ⟨⟨a,m,w,(EnvelopeBridge _).2.trans k.liminf_eq⟩,?_⟩
  rintro _ ⟨b,n,p,rfl⟩
  rw [(EnvelopeBridge _).2]
  exact (seqWithin n p).liminf_le_liminf_comp (u := Real.toEReal ∘ f)
abbrev LeastStreamLowerValue := exercise_9_3_4_challenge_lower

end Tao.Analysis1.Chapter09
