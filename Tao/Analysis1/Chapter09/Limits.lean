import Tao.Analysis1.Chapter09.Algebra
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 237:36-39 A single weak tolerance bounds every output.
def definition_9_3_1 (X : Set ℝ) (f : ℝ → ℝ) (L e : ℝ) :=
  0 < e ∧ ∀ y ∈ X, |f y - L| ≤ e
abbrev CloseOn := definition_9_3_1

-- 238:4-8 Squaring on the two indicated windows gives the stated endpoint bounds.
theorem example_9_3_2 :
    (∀ x ∈ Icc (1:ℝ) 3, x^2 ∈ Icc (1:ℝ) 9) ∧ CloseOn (Icc 1 3) (·^2) 4 5 ∧
    (∀ x ∈ Icc (1.9:ℝ) 2.1, x^2 ∈ Icc (3.61:ℝ) 4.41) ∧
    CloseOn (Icc 1.9 2.1) (·^2) 4 0.41 := by
  refine ⟨?_,⟨by norm_num,?_⟩,?_,⟨by norm_num,?_⟩⟩ <;>
    intro x h <;> simp only [mem_Icc,abs_le] at * <;> constructor <;>
    nlinarith [h.1,h.2,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
abbrev SquaringWindows := example_9_3_2

-- 238:9-13 Near an adherent center the input radius is strict.
def definition_9_3_3 (X : Set ℝ) (f : ℝ → ℝ) (x L e : ℝ) :=
  AdherentTo X x ∧ ∃ d : ℝ, 0 < d ∧ CloseOn {y ∈ X | |y-x| < d} f L e
abbrev LocallyClose := definition_9_3_3

theorem adheres {X : Set ℝ} {x : ℝ} (h : x ∈ X) : AdherentTo X x :=
  (AdherenceBridge _ _).mpr (subset_closure h)

-- 238:14-20 At two, the hundredth window succeeds where global tenth accuracy fails.
theorem example_9_3_4 : ¬CloseOn (Icc 1 3) (·^2) 4 0.1 ∧
    (∀ x : ℝ, |x-2| < 0.01 → x ∈ Ioo 1.99 2.01 ∧ x^2 ∈ Ioo 3.9601 4.0401) ∧
    LocallyClose (Icc 1 3) (·^2) 2 4 0.1 := by
  have k (x : ℝ) (h : |x-2| < 0.01) : x ∈ Ioo 1.99 2.01 ∧ x^2 ∈ Ioo 3.9601 4.0401 := by
    obtain ⟨a,b⟩ := abs_lt.mp h
    have l : 1.99 < x := by linarith
    have u : x < 2.01 := by linarith
    exact ⟨⟨l,u⟩,by nlinarith,by nlinarith [mul_pos (sub_pos.mpr u) (show 0 < 2.01+x by linarith)]⟩
  refine ⟨fun h => ?_,k,adheres (by norm_num),0.01,by norm_num,by norm_num,fun x h => ?_⟩
  · have p := h.2 1 (by norm_num)
    norm_num at p
  · exact abs_le.mpr (by constructor <;> linarith [(k x h.2).2.1,(k x h.2).2.2])
abbrev SquareNearTwo := example_9_3_4

-- 238:21-27 At the upper endpoint the window is half open.
theorem example_9_3_5 :
    ¬CloseOn (Icc 1 3) (·^2) 9 0.1 ∧
    {x ∈ Icc (1:ℝ) 3 | |x-3| < 0.01} = Ioc 2.99 3 ∧
    (∀ x ∈ Ioc (2.99:ℝ) 3, x^2 ∈ Ioc (8.9401:ℝ) 9) ∧
    LocallyClose (Icc 1 3) (·^2) 3 9 0.1 := by
  have E : {x ∈ Icc (1:ℝ) 3 | |x-3| < 0.01} = Ioc 2.99 3 := by
    ext x
    simp only [mem_setOf_eq,mem_Icc,abs_lt,mem_Ioc]
    constructor
    · rintro ⟨⟨_,u⟩,l,_⟩
      exact ⟨by linarith,u⟩
    · rintro ⟨l,u⟩
      exact ⟨⟨by linarith,u⟩,by linarith,by linarith⟩
  have k (x : ℝ) (m : x ∈ Ioc (2.99:ℝ) 3) : x^2 ∈ Ioc (8.9401:ℝ) 9 := by
    obtain ⟨l,u⟩ := m
    exact ⟨by nlinarith,by nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 3+x by linarith)]⟩
  refine ⟨fun h => ?_,E,k,adheres (by norm_num),0.01,by norm_num,by norm_num,fun x h => ?_⟩
  · have p := h.2 1 (by norm_num)
    norm_num at p
  · rw [E] at h
    exact abs_le.mpr (by constructor <;> linarith [(k x h).1,(k x h).2])
abbrev SquareNearThree := example_9_3_5

-- 238:28-32 Require adherence as well as all local tolerances; no automatic puncture.
def definition_9_3_6 (E : Set ℝ) (f : ℝ → ℝ) (x L : ℝ) :=
  AdherentTo E x ∧ ∀ e, 0 < e → LocallyClose E f x L e
abbrev HasValue := definition_9_3_6

-- 238:32-34 Divergence is failure of every real candidate at an admissible point.
def definition_9_3_6_diverges (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  AdherentTo E x ∧ ¬∃ L, HasValue E f x L
abbrev NoValue := definition_9_3_6_diverges

variable {E X : Set ℝ} {f g : ℝ → ℝ} {x L M : ℝ}

-- 238:35-37 Expand both restrictions into explicit quantifiers.
theorem p238_l35 (a : AdherentTo E x) :
    HasValue E f x L ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ E, |y-x| < d → |f y-L| ≤ e := by
  constructor
  · intro h e p
    obtain ⟨d,q,_,r⟩ := (h.2 e p).2
    exact ⟨d,q,fun y m b => r y ⟨m,b⟩⟩
  · intro h
    refine ⟨a,fun e p => ⟨a,?_⟩⟩
    obtain ⟨d,q,r⟩ := h e p
    exact ⟨d,q,p,fun y m => r y m.1 m.2⟩
abbrev ValueEpsilonDelta := @p238_l35

-- 238:28-37 Halve the output tolerance to recover the metric filter test.
theorem definition_9_3_6_iff (a : AdherentTo E x) :
    HasValue E f x L ↔ Tendsto f (𝓝[E] x) (𝓝 L) := by
  rw [p238_l35 a,Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq]
  constructor
  · intro h e p
    obtain ⟨d,q,k⟩ := h _ (half_pos p)
    exact ⟨d,q,fun {y} m l => (k y m l).trans_lt (half_lt_self p)⟩
  · intro h e p
    obtain ⟨d,q,k⟩ := h e p
    exact ⟨d,q,fun _ m l => (k m l).le⟩
abbrev ValueFilterBridge := @definition_9_3_6_iff

theorem valueT (h : HasValue E f x L) : Tendsto f (𝓝[E] x) (𝓝 L) :=
  (definition_9_3_6_iff h.1).mp h

theorem valueEq (a : AdherentTo E x) (h : ∀ y ∈ E, f y = L) : HasValue E f x L :=
  (definition_9_3_6_iff a).mpr (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
    fun y m => (h y m).symm))

-- 238:28-32 Values off the restriction are irrelevant; every subtype map extends.
theorem p238_l29 (h : E ⊆ X) (a : AdherentTo E x) (u : X → ℝ) :
    (∃ v : ℝ → ℝ, ∀ y : X, v y = u y) ∧
    ((∀ y : X, f y = u y) → (∀ y : X, g y = u y) → (HasValue E f x L ↔ HasValue E g x L)) := by
  classical
  refine ⟨⟨fun y => if m : y ∈ X then u ⟨y,m⟩ else 0,fun y => by simp⟩,fun p q => ?_⟩
  rw [definition_9_3_6_iff a,definition_9_3_6_iff a]
  exact tendsto_congr' (eventually_mem_nhdsWithin.mono fun y m =>
    (p ⟨y,h m⟩).trans (q ⟨y,h m⟩).symm)
abbrev AmbientExtension := @p238_l29

-- 239:14-17 A thousandth input tolerance gives hundredth accuracy.
theorem example_9_3_8 : LocallyClose (Icc 1 3) (·^2) 2 4 0.01 := by
  refine ⟨adheres (by norm_num),0.001,by norm_num,by norm_num,fun y m => ?_⟩
  obtain ⟨l,u⟩ := abs_lt.mp m.2
  have k := mul_pos (sub_pos.mpr u) (show 0 < y+2.001 by linarith)
  exact abs_le.mpr (by constructor <;> nlinarith)
abbrev SquareFinerWindow := example_9_3_8

theorem seqWithin {u : Stream} (m : ∀ i, u i ∈ E) (t : Approaches u x) :
    Tendsto u atTop (𝓝[E] x) := tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall m⟩

-- 244:13-13 A failed local bound selects counterexamples at all positive reciprocal scales.
theorem exercise_9_3_1 (a : AdherentTo E x) :
    HasValue E f x L ↔ ∀ u : Stream, (∀ i, u i ∈ E) → Approaches u x → Approaches (f ∘ u) L := by
  refine ⟨fun h _ m t => (valueT h).comp (seqWithin m t),fun h => ?_⟩
  rw [p238_l35 a]
  by_contra! bad
  obtain ⟨e,p,k⟩ := bad
  choose u m b v using fun i => k _ (fracPos i)
  have t : Approaches u x := by
    apply (WeakLimitCriterion _ _).mpr
    intro d q
    obtain ⟨N,r⟩ := (WeakLimitCriterion _ _).mp UnitFractionLimit d q
    exact ⟨N,fun i hi => (b i).le.trans (by simpa [abs_of_pos (fracPos i)] using r i hi)⟩
  obtain ⟨N,r⟩ := (WeakLimitCriterion _ _).mp (h u m t) e p
  exact (v N).not_ge (r N le_rfl)
abbrev ValueSequenceProof := @exercise_9_3_1

-- 239:21-30 The sequence test uses every stream in E, indexed from zero.
abbrev proposition_9_3_9 := @exercise_9_3_1
abbrev ValueSequenceTest := @proposition_9_3_9

-- 239:34-36 Apply the test to an individual stream in the stated set.
theorem remark_9_3_10 (h : HasValue E f x L) (u : Stream) (m : ∀ i, u i ∈ E)
    (t : Approaches u x) : Approaches (f ∘ u) L := (valueT h).comp (seqWithin m t)
abbrev CarrySequence := @remark_9_3_10

-- 239:37-40 With no adherence the bare filter condition admits every candidate.
theorem remark_9_3_11 (h : ¬AdherentTo E x) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E] x) (𝓝 L) := by
  rw [AdherenceBridge,mem_closure_iff_nhdsWithin_neBot] at h
  rw [not_neBot.mp h]
  exact tendsto_bot
abbrev VacuousCandidates := @remark_9_3_11

-- 240:4-8 Renaming the bound variable leaves the value unchanged.
theorem remark_9_3_12 : HasValue E (fun y => f y) x L ↔ HasValue E (fun z => f z) x L :=
  Iff.rfl
abbrev ValueBinderRename := @remark_9_3_12

-- 240:11-25 A single approaching stream in E suffices to establish uniqueness.
theorem corollary_9_3_13 (h : HasValue E f x L) (k : HasValue E f x M) : L = M := by
  obtain ⟨u,m,t⟩ := (AdherentSequence _ _).mp h.1
  exact tendsto_nhds_unique (remark_9_3_10 h u m t) (remark_9_3_10 k u m t)
abbrev UniqueValue := @corollary_9_3_13

variable (h : HasValue E f x L) (k : HasValue E g x M)
include h k in
-- 240:28-241:7 Use the sum law on every approaching stream.
theorem proposition_9_3_14_add : HasValue E (f+g) x (L+M) :=
  (exercise_9_3_1 h.1).mpr fun u m t =>
    theorem_6_1_19_a (remark_9_3_10 h u m t) (remark_9_3_10 k u m t)
abbrev AddValues := @proposition_9_3_14_add

include h k in
-- 240:28-32 Subtract the two values.
theorem proposition_9_3_14_sub : HasValue E (f-g) x (L-M) :=
  (definition_9_3_6_iff h.1).mpr ((valueT h).sub (valueT k))
abbrev SubtractValues := @proposition_9_3_14_sub

include h k in
-- 240:28-33 Maxima commute with the limit.
theorem proposition_9_3_14_max : HasValue E (f ⊔ g) x (max L M) :=
  (definition_9_3_6_iff h.1).mpr ((valueT h).max (valueT k))
abbrev MaxValues := @proposition_9_3_14_max

include h k in
-- 240:28-34 Minima commute with the limit.
theorem proposition_9_3_14_min : HasValue E (f ⊓ g) x (min L M) :=
  (definition_9_3_6_iff h.1).mpr ((valueT h).min (valueT k))
abbrev MinValues := @proposition_9_3_14_min

include h k in
-- 240:28-34 Multiply the values.
theorem proposition_9_3_14_mul : HasValue E (f*g) x (L*M) :=
  (definition_9_3_6_iff h.1).mpr ((valueT h).mul (valueT k))
abbrev MultiplyValues := @proposition_9_3_14_mul

include h in
-- 240:34-35 Scale by any real constant.
theorem proposition_9_3_14_scale (c : ℝ) : HasValue E (c • f) x (c*L) :=
  (definition_9_3_6_iff h.1).mpr (tendsto_const_nhds.mul (valueT h))
abbrev ScaleValue := @proposition_9_3_14_scale

include h k in
-- 240:35-36 Require nonvanishing both throughout E and in the limit.
theorem proposition_9_3_14_div (p : ∀ y ∈ E, g y ≠ 0) (q : M ≠ 0) : HasValue E (f/g) x (L/M) :=
  (exercise_9_3_1 h.1).mpr fun u m t =>
    theorem_6_1_19_f (remark_9_3_10 h u m t) (remark_9_3_10 k u m t) q (fun i => p _ (m i))
abbrev DivideValues := @proposition_9_3_14_div

include h k in
-- 244:14-14 Collect the six remaining rules including the restricted division rule.
theorem exercise_9_3_2 : HasValue E (f-g) x (L-M) ∧ HasValue E (f ⊔ g) x (max L M) ∧
    HasValue E (f ⊓ g) x (min L M) ∧ HasValue E (f*g) x (L*M) ∧
    (∀ c : ℝ, HasValue E (c • f) x (c*L)) ∧
    ((∀ y ∈ E, g y ≠ 0) → M ≠ 0 → HasValue E (f/g) x (L/M)) :=
  ⟨proposition_9_3_14_sub h k,proposition_9_3_14_max h k,proposition_9_3_14_min h k,
    proposition_9_3_14_mul h k,proposition_9_3_14_scale h,proposition_9_3_14_div h k⟩
abbrev RemainingValueRules := @exercise_9_3_2

-- 241:40-47 Constants and the identity have the expected limits by the sequence test.
theorem p241_l40 (x c : ℝ) : HasValue univ (fun _ => c) x c ∧ HasValue univ id x x :=
  ⟨(exercise_9_3_1 (adheres (mem_univ x))).mpr fun _ _ _ => tendsto_const_nhds,
    (exercise_9_3_1 (adheres (mem_univ x))).mpr fun _ _ t => t⟩
abbrev BasicValues := p241_l40

-- 241:47-57 Squaring, scaling and a monic quadratic follow.
theorem p241_l47 (x c d : ℝ) :
    HasValue univ (·^2) x (x^2) ∧ HasValue univ (fun y => c*y) x (c*x) ∧
    HasValue univ (fun y => y^2+c*y+d) x (x^2+c*x+d) := by
  have t := (BasicValues x d).2
  have s : HasValue univ (·^2) x (x^2) := by
    simp only [pow_two]; exact proposition_9_3_14_mul t t
  have l := proposition_9_3_14_scale t c
  exact ⟨s,l,proposition_9_3_14_add (proposition_9_3_14_add s l) (BasicValues x d).1⟩
abbrev QuadraticValues := p241_l47

include h in
-- 242:4-7 Restricting to a smaller set preserves a limit if adherence remains.
theorem p242_l04 (s : X ⊆ E) (a : AdherentTo X x) : HasValue X f x L :=
  (definition_9_3_6_iff a).mpr ((valueT h).mono_left (nhdsWithin_mono _ s))
abbrev RestrictValue := @p242_l04

-- 242:8-19 Sign takes the three specified values.
def example_9_3_16_sign (y : ℝ) : ℝ := if 0 < y then 1 else if y = 0 then 0 else -1
abbrev Signum := example_9_3_16_sign

theorem rightAdheres (x : ℝ) : AdherentTo (Ioi x) x := by simp [AdherenceBridge,closure_Ioi]
theorem leftAdheres (x : ℝ) : AdherentTo (Iio x) x := by simp [AdherenceBridge,closure_Iio]
theorem punctureAdheres (x : ℝ) : AdherentTo (univ \ {x}) x :=
  clusterOfSide (.inl ⟨x+1,by linarith,subset_univ _⟩)

-- 242:20-23 The opposite ray limits rule out a whole-line limit.
theorem example_9_3_16 :
    HasValue (Ioi 0) Signum 0 1 ∧ HasValue (Iio 0) Signum 0 (-1) ∧ NoValue univ Signum 0 := by
  have r : HasValue (Ioi 0) Signum 0 1 :=
    valueEq (rightAdheres _) fun y p => if_pos p
  have l : HasValue (Iio 0) Signum 0 (-1) :=
    valueEq (leftAdheres _) fun y p => by
      change y < 0 at p
      simp [Signum,example_9_3_16_sign,p.not_gt,p.ne]
  refine ⟨r,l,adheres (mem_univ _),?_⟩
  rintro ⟨v,t⟩
  linarith [corollary_9_3_13 (p242_l04 t (subset_univ _) r.1) r,
    corollary_9_3_13 (p242_l04 t (subset_univ _) l.1) l]
abbrev OppositeSignLimits := example_9_3_16

-- 242:23-29 Squaring is insensitive to any admissible restriction.
theorem example_9_3_16_square (a : AdherentTo E x) : HasValue E (·^2) x (x^2) :=
  p242_l04 (QuadraticValues x 0 0).1 (subset_univ _) a
abbrev SquareOnAnySet := @example_9_3_16_square

def spike (y : ℝ) : ℝ := if y = 0 then 1 else 0

-- 238:38-239:13 Removing zero changes divergence to convergence for the single spike.
theorem remark_9_3_7 : HasValue (univ \ {0}) spike 0 0 ∧ NoValue univ spike 0 := by
  have p : HasValue (univ \ {0}) spike 0 0 :=
    valueEq (punctureAdheres _) fun y m => if_neg m.2
  refine ⟨p,adheres (mem_univ _),?_⟩
  rintro ⟨v,t⟩
  have l := corollary_9_3_13 (p242_l04 t diff_subset p.1) p
  have k := remark_9_3_10 t (fun _ => 0) (fun _ => mem_univ _) tendsto_const_nhds
  have u : v = spike 0 := tendsto_nhds_unique k tendsto_const_nhds
  simp [spike,l] at u
abbrev SpikeLimitContrast := remark_9_3_7

-- 242:30-41 Changing the exceptional value to zero makes the whole-line limit exist.
theorem example_9_3_17 :
    HasValue (univ \ {0}) spike 0 0 ∧ NoValue univ spike 0 ∧
    HasValue univ (Function.update spike 0 0) 0 0 := by
  refine ⟨SpikeLimitContrast.1,SpikeLimitContrast.2,valueEq (adheres (mem_univ _)) ?_⟩
  intro y _
  by_cases p : y = 0 <;> simp [Function.update,spike,p]
abbrev RepairSpike := example_9_3_17

-- 244:15-15 Intersecting with a neighborhood preserves the source filter.
theorem exercise_9_3_3 (E : Set ℝ) (x d : ℝ) (p : 0 < d) :
    𝓝[E ∩ Ioo (x-d) (x+d)] x = 𝓝[E] x :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
abbrev LocalSourceFilter := exercise_9_3_3

-- 242:42-243:11 Existence with a specified value is local, including at missing centers.
theorem proposition_9_3_18 (a : AdherentTo E x) (d : ℝ) (p : 0 < d) :
    HasValue E f x L ↔ HasValue (E ∩ Ioo (x-d) (x+d)) f x L := by
  have b : AdherentTo (E ∩ Ioo (x-d) (x+d)) x := by
    rwa [AdherenceBridge,mem_closure_iff_nhdsWithin_neBot,LocalSourceFilter _ _ _ p,
      ← mem_closure_iff_nhdsWithin_neBot,← AdherenceBridge]
  rw [definition_9_3_6_iff a,definition_9_3_6_iff b,LocalSourceFilter _ _ _ p]
abbrev LocalValue := @proposition_9_3_18

-- 244:19-23 Squeeze between two functions on the same restriction.
theorem exercise_9_3_5 (u v w : ℝ → ℝ) (b : ∀ y ∈ E, u y ≤ v y ∧ v y ≤ w y)
    (l : HasValue E u x L) (r : HasValue E w x L) : HasValue E v x L :=
  (definition_9_3_6_iff l.1).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' (valueT l)
    (valueT r) (eventually_mem_nhdsWithin.mono fun _ m => (b _ m).1)
    (eventually_mem_nhdsWithin.mono fun _ m => (b _ m).2))
abbrev SqueezeValues := @exercise_9_3_5

end Tao.Analysis1.Chapter09
