import Lebl.BasicAnalysis1.Chapter02.LimitLaws
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y : Sequence} {a b : ℝ} {φ : ℕ → ℕ}

abbrev high (x : Sequence) := limsup x atTop
abbrev low (x : Sequence) := liminf x atTop
abbrev upper (x : Sequence) (n : ℕ) := sSup (x '' Ici n)
abbrev lower (x : Sequence) (n : ℕ) := sInf (x '' Ici n)
theorem ub (h : bounded x) {f : Filter ℕ} : f.IsBoundedUnder (· ≤ ·) x := by
  obtain ⟨M,m⟩ := (p051_l14.mp h).1
  exact ⟨M, show ∀ᶠ i in f, x i ≤ M from Eventually.of_forall fun i => m (mem_range_self i)⟩
theorem lb (h : bounded x) {f : Filter ℕ} : f.IsBoundedUnder (· ≥ ·) x := by
  obtain ⟨M,m⟩ := (p051_l14.mp h).2
  exact ⟨M, show ∀ᶠ i in f, M ≤ x i from Eventually.of_forall fun i => m (mem_range_self i)⟩
theorem subBound (h : bounded x) (φ : ℕ → ℕ) : bounded (x ∘ φ) := by
  obtain ⟨B,hB⟩ := h; exact ⟨B,fun i => hB (φ i)⟩
theorem tailNE (x : Sequence) (n : ℕ) : (x '' Ici n).Nonempty := ⟨_,n,mem_Ici.mpr le_rfl,rfl⟩
theorem tailBounds (h : bounded x) {n i : ℕ} (hi : n ≤ i) :
    lower x n ≤ x i ∧ x i ≤ upper x n :=
  ⟨csInf_le ((p051_l14.mp h).2.mono (image_subset_range ..)) ⟨i,hi,rfl⟩,
   le_csSup ((p051_l14.mp h).1.mono (image_subset_range ..)) ⟨i,hi,rfl⟩⟩

theorem p073_l23 (h : bounded x) (n : ℕ) :
    IsGLB (x '' Ici n) (lower x n) ∧ IsLUB (x '' Ici n) (upper x n) ∧
      x n ∈ Icc (lower x n) (upper x n) :=
  ⟨isGLB_csInf (tailNE x n) ((p051_l14.mp h).2.mono (image_subset_range ..)),
   isLUB_csSup (tailNE x n) ((p051_l14.mp h).1.mono (image_subset_range ..)),
   tailBounds h le_rfl⟩
abbrev TailEnclosure := @p073_l23

theorem definition_2_3_1 (h : bounded x) :
    Lim (upper x) (high x) ∧ Lim (lower x) (low x) := by
  constructor
  · apply tendsto_atTop_isGLB
    · intro i j hij
      apply csSup_le (tailNE x j)
      rintro _ ⟨k,hk,rfl⟩; exact (tailBounds h (hij.trans hk)).2
    constructor
    · rintro _ ⟨n,rfl⟩
      exact limsup_le_of_le (lb h).isCoboundedUnder_le
        (eventually_atTop.2 ⟨n,fun i hi => (tailBounds h hi).2⟩)
    · intro c hc
      apply le_limsup_of_le (ub h)
      intro d hd
      obtain ⟨n,hn⟩ := eventually_atTop.mp hd
      exact (hc (mem_range_self n)).trans (csSup_le (tailNE x n) (by
        rintro _ ⟨i,hi,rfl⟩; exact hn i hi))
  · apply tendsto_atTop_isLUB
    · intro i j hij
      apply le_csInf (tailNE x j)
      rintro _ ⟨k,hk,rfl⟩; exact (tailBounds h (hij.trans hk)).1
    constructor
    · rintro _ ⟨n,rfl⟩
      exact le_liminf_of_le (ub h).isCoboundedUnder_ge
        (eventually_atTop.2 ⟨n,fun i hi => (tailBounds h hi).1⟩)
    · intro c hc
      apply liminf_le_of_le (lb h)
      intro d hd
      obtain ⟨n,hn⟩ := eventually_atTop.mp hd
      exact (le_csInf (tailNE x n) (by rintro _ ⟨i,hi,rfl⟩; exact hn i hi)).trans
        (hc (mem_range_self n))
abbrev TailExtremaLimits := @definition_2_3_1

theorem exercise_2_3_1 (h : bounded x) : bounded (upper x) ∧ bounded (lower x) :=
  ⟨proposition_2_1_7 ⟨_,(definition_2_3_1 h).1⟩,proposition_2_1_7 ⟨_,(definition_2_3_1 h).2⟩⟩
abbrev BoundedTailExtrema := @exercise_2_3_1
theorem exercise_2_3_2 (h : bounded x) : Monotone (lower x) := by
  intro i j hij; apply le_csInf (tailNE x j)
  rintro _ ⟨k,hk,rfl⟩; exact (tailBounds h (hij.trans hk)).1
abbrev RisingFloors := @exercise_2_3_2
theorem falling (h : bounded x) : Antitone (upper x) := by
  intro i j hij; apply csSup_le (tailNE x j)
  rintro _ ⟨k,hk,rfl⟩; exact (tailBounds h (hij.trans hk)).2

theorem proposition_2_3_2 (h : bounded x) :
    (Antitone (upper x) ∧ bounded (upper x)) ∧ (Monotone (lower x) ∧ bounded (lower x)) ∧
    high x = ⨅ n, upper x n ∧ low x = ⨆ n, lower x n ∧ low x ≤ high x := by
  obtain ⟨u,v⟩ := definition_2_3_1 h
  exact ⟨⟨falling h,(exercise_2_3_1 h).1⟩,⟨exercise_2_3_2 h,(exercise_2_3_1 h).2⟩,
    tendsto_nhds_unique u (tendsto_atTop_ciInf (falling h) u.bddBelow_range),
    tendsto_nhds_unique v (tendsto_atTop_ciSup (exercise_2_3_2 h) v.bddAbove_range),
    liminf_le_limsup (ub h) (lb h)⟩
abbrev MonotoneEnvelopes := @proposition_2_3_2

def sublimit (x : Sequence) (a : ℝ) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (x ∘ φ) a
theorem theorem_2_3_4 (h : bounded x) : sublimit x (high x) ∧ sublimit x (low x) :=
  ⟨(MapClusterPt.limsup (lb h).isCoboundedUnder_le (ub h)).tendsto_subseq,
   (MapClusterPt.liminf (ub h).isCoboundedUnder_ge (lb h)).tendsto_subseq⟩
abbrev BothExtremesAreSublimits := @theorem_2_3_4

theorem proposition_2_3_5 (h : bounded x) :
    (conv x ↔ low x = high x) ∧ ∀ a, Lim x a → low x = a ∧ high x = a :=
  ⟨⟨fun ⟨_,t⟩ => t.liminf_eq.trans t.limsup_eq.symm,fun e =>
    ⟨_,tendsto_of_liminf_eq_limsup e rfl (ub h) (lb h)⟩⟩,fun _ t => ⟨t.liminf_eq,t.limsup_eq⟩⟩
abbrev ConvergenceByEnvelopes := @proposition_2_3_5

theorem proposition_2_3_6 (h : bounded x) (m : StrictMono φ) :
    low x ≤ low (x ∘ φ) ∧ low (x ∘ φ) ≤ high (x ∘ φ) ∧ high (x ∘ φ) ≤ high x :=
  ⟨m.tendsto_atTop.liminf_le_liminf_comp (ub h).isCoboundedUnder_ge (lb h),
    liminf_le_limsup (ub (subBound h φ)) (lb (subBound h φ)),
    m.tendsto_atTop.limsup_comp_le_limsup (lb h).isCoboundedUnder_le (ub h)⟩
abbrev NestedSublimitBounds := @proposition_2_3_6

theorem exercise_2_3_3 (h : bounded x) (m : StrictMono φ) : low x ≤ low (x ∘ φ) :=
  (proposition_2_3_6 h m).1
abbrev SubsequenceRaisesLowerLimit := @exercise_2_3_3

theorem p077_l50 (h : bounded x) : IsLeast {a | sublimit x a} (low x) ∧
    IsGreatest {a | sublimit x a} (high x) := by
  refine ⟨⟨(theorem_2_3_4 h).2,?_⟩,⟨(theorem_2_3_4 h).1,?_⟩⟩ <;> rintro a ⟨φ,m,t⟩
  · exact (exercise_2_3_3 h m).trans_eq t.liminf_eq
  · exact t.limsup_eq.symm.trans_le (proposition_2_3_6 h m).2.2
abbrev ExtremeSublimits := @p077_l50

theorem proposition_2_3_7 (h : bounded x) : Lim x a ↔ ∀ b, sublimit x b → b = a := by
  constructor
  · rintro t b ⟨φ,m,u⟩; exact tendsto_nhds_unique u (t.comp m.tendsto_atTop)
  · intro g
    exact tendsto_of_liminf_eq_limsup (g _ (theorem_2_3_4 h).2)
      (g _ (theorem_2_3_4 h).1) (ub h) (lb h)
abbrev UniqueSublimitCriterion := @proposition_2_3_7
abbrev exercise_2_3_4 := @proposition_2_3_7
abbrev AllConvergentSamplesAgree := @exercise_2_3_4
theorem theorem_2_3_8 (h : bounded x) : ∃ a, sublimit x a := ⟨_,(theorem_2_3_4 h).1⟩
abbrev BolzanoWeierstrass := @theorem_2_3_8
theorem p078_l18 {E : Type*} [MetricSpace E] [ProperSpace E] (u : ℕ → E)
    (h : Bornology.IsBounded (range u)) :
    ∃ a : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  obtain ⟨a,_,g⟩ := tendsto_subseq_of_bounded (x := u) h (fun i => mem_range_self i)
  exact ⟨a,g⟩
abbrev ProperSpaceSubsequence := @p078_l18

abbrev spikes : Sequence := fun i => if i%2 = 0 then (idx i+1)/idx i else 0
theorem example_2_3_3 : (∀ n, lower spikes n = 0 ∧
    upper spikes n = (idx (n+n%2)+1)/idx (n+n%2)) ∧
    low spikes = 0 ∧ high spikes = 1 ∧ ¬conv spikes := by
  let u := fun i => (idx i+1)/idx i
  have p (i) : 0 < u i := by have := idxPos i; unfold u; positivity
  have f (n) : IsLeast (spikes '' Ici n) 0 := by
    refine ⟨⟨evens n,by unfold evens; show n ≤ _; omega,by simp [spikes,evens]⟩,?_⟩
    rintro _ ⟨i,_,rfl⟩; unfold spikes; split; exact (p i).le; exact le_rfl
  have g (n) : IsGreatest (spikes '' Ici n) (u (n+n%2)) := by
    refine ⟨⟨_,Nat.le_add_right n (n%2),if_pos (show (n+n%2)%2 = 0 by omega)⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩; change n ≤ i at hi
    unfold spikes; split
    · exact exercise_2_1_10.1 (show n+n%2 ≤ i by omega)
    · exact (p _).le
  have h : bounded spikes := by
    have all : Ici (0 : ℕ) = univ := Set.ext fun i => by simp
    rw [p051_l14,← image_univ,← all]
    exact ⟨⟨_,(g 0).2⟩,⟨_,(f 0).2⟩⟩
  obtain ⟨hu,hl⟩ := definition_2_3_1 h
  have z : low spikes = 0 := tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (f n).csInf_eq.symm))
  have o : high spikes = 1 := tendsto_nhds_unique hu
    ((exercise_2_1_10.2.2.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n (n%2))
      tendsto_id)).congr' (Eventually.of_forall fun n => (g n).csSup_eq.symm))
  exact ⟨fun n => ⟨(f n).csInf_eq,(g n).csSup_eq⟩,z,o,
    by rw [(proposition_2_3_5 h).1,z,o]; norm_num⟩
abbrev OddSpikes := example_2_3_3

theorem p075_l28_counterexample :
    ∃ x : Sequence, bounded x ∧ Subsequence x (upper x) ∧ Subsequence x (lower x) := by
  let x : Sequence := fun _ => 0
  have e (n : ℕ) : x '' Ici n = {0} := by
    ext z
    constructor
    · rintro ⟨i,_,rfl⟩; rfl
    · intro hz
      exact ⟨n,mem_Ici.mpr le_rfl,(mem_singleton_iff.mp hz).symm⟩
  exact ⟨x,⟨0,fun _ => by simp [x]⟩,⟨id,strictMono_id,funext fun n => by
    rw [upper,e,csSup_singleton]; rfl⟩,⟨id,strictMono_id,funext fun n => by
    rw [lower,e,csInf_singleton]; rfl⟩⟩
abbrev ConstantEnvelopeSamples := p075_l28_counterexample

theorem p075_l33 : (∀ n, lower reciprocal n = 0) ∧ ¬Subsequence reciprocal (lower reciprocal) := by
  have z (n) : lower reciprocal n = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto example_2_1_4
      exact (eventually_ge_atTop n).mono fun i hi =>
        (tailBounds (proposition_2_1_7 ⟨_,example_2_1_4⟩) hi).1
    · apply le_csInf (tailNE ..)
      rintro _ ⟨i,_,rfl⟩; exact (one_div_pos.mpr (idxPos i)).le
  exact ⟨z,fun ⟨φ,_,e⟩ => p052_l19 ⟨φ 0,by simpa [e] using z 0⟩⟩
abbrev FloorNeedNotBeSample := p075_l33

theorem p075_l28_corrected :
    (∃ x : Sequence, bounded x ∧ ¬Subsequence x (upper x)) ∧
    (∃ x : Sequence, bounded x ∧ ¬Subsequence x (lower x)) := by
  have b := proposition_2_1_7 ⟨_,example_2_1_4⟩
  have c : bounded (-reciprocal) := proposition_2_1_7 ⟨_,example_2_1_4.neg⟩
  refine ⟨⟨-reciprocal,c,?_⟩,⟨reciprocal,b,p075_l33.2⟩⟩
  rintro ⟨φ,_,e⟩
  have z : 0 ≤ upper (-reciprocal) 0 := by
    simpa only [neg_zero] using le_of_tendsto example_2_1_4.neg
      (Eventually.of_forall fun i => (tailBounds c (Nat.zero_le i)).2)
  rw [e,Function.comp_apply,Pi.neg_apply] at z
  exact (neg_neg_of_pos (one_div_pos.mpr (idxPos (φ 0)))).not_ge z
abbrev NeitherEnvelopeNeedBeSampled := p075_l28_corrected

theorem p077_l36 : ¬Subsequence (upper swing) (upper (swing ∘ odds)) := by
  rintro ⟨φ,_,h⟩
  have e := congrFun h 0
  have l := (tailBounds p054_l24.1 (show φ 0 ≤ evens (φ 0) by unfold evens; omega)).2
  have g : upper (swing ∘ odds) 0 ≤ -1 := by
    apply csSup_le (tailNE ..); rintro _ ⟨i,_,rfl⟩; simp
  rw [swingEven] at l
  simp only [Function.comp_apply] at e; linarith
abbrev SamplingCanChangeEnvelope := p077_l36

theorem p077_l40 (h : bounded x) (m : StrictMono φ) (n : ℕ) :
    (x ∘ φ) '' Ici n ⊆ x '' Ici n ∧ upper (x ∘ φ) n ≤ upper x n := by
  have s : (x ∘ φ) '' Ici n ⊆ x '' Ici n := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨φ i,(show n ≤ i from hi).trans (p058_l51 m i),rfl⟩
  exact ⟨s,csSup_le (tailNE ..) (fun _ e => (p073_l23 h n).2.1.1 (s e))⟩
abbrev SampledTailInclusion := @p077_l40

theorem exercise_2_3_5_a :
    let u := fun i => swing i / idx i
    high u = 0 ∧ low u = 0 := by
  intro u
  have t : Lim u 0 := exercise_2_1_7_a.mpr (example_2_1_4.congr' (Eventually.of_forall
    fun i => by simp only [u,abs_div,swingAbs,abs_of_pos (idxPos i),reciprocal]))
  exact ⟨t.limsup_eq,t.liminf_eq⟩
abbrev DampedEnvelopes := exercise_2_3_5_a

theorem exercise_2_3_5_b :
    let u := fun i => (idx i-1)*swing i / idx i
    high u = 1 ∧ low u = -1 := by
  intro u
  have e (i) : u i = (1-reciprocal i)*swing i := by
    have := idxPos i; unfold u reciprocal; field_simp
  have h (i) : |u i| ≤ 1 := by
    rw [e,abs_mul,swingAbs,mul_one,abs_le]
    have := (abs_le.mp (p051_l23.1 i)).2
    constructor <;> linarith [(p062_l48.1 i).2]
  have t : Lim (fun i => 1-reciprocal i) 1 := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub example_2_1_4
  obtain ⟨mn,mx⟩ := p077_l50 (x := u) ⟨1,h⟩
  have a : sublimit u 1 := ⟨evens,evensStrict,(t.comp evensStrict.tendsto_atTop).congr'
    (Eventually.of_forall fun i => by simp [e])⟩
  have b : sublimit u (-1) := ⟨odds,oddsStrict,(t.comp oddsStrict.tendsto_atTop).neg.congr'
    (Eventually.of_forall fun i => by simp [e])⟩
  have k {c} (hc : sublimit u c) : c ∈ Icc (-1:ℝ) 1 := by
    obtain ⟨φ,_,t⟩ := hc; exact (corollary_2_2_4 t).2 _ _ fun i => abs_le.mp (h (φ i))
  exact ⟨le_antisymm (k mx.1).2 (mx.2 a),le_antisymm (mn.2 b) (k mn.1).1⟩
abbrev AsymptoticSigns := exercise_2_3_5_b

theorem exercise_2_3_6 (h : bounded x) (g : bounded y) (e : ∀ n, x n ≤ y n) :
    high x ≤ high y ∧ low x ≤ low y :=
  ⟨limsup_le_limsup (Eventually.of_forall e) (lb h).isCoboundedUnder_le (ub g),
   liminf_le_liminf (Eventually.of_forall e) (lb h) (ub g).isCoboundedUnder_ge⟩
abbrev EnvelopesPreserveOrder := @exercise_2_3_6
theorem exercise_2_3_7_a (h : bounded x) (g : bounded y) : bounded (x+y) := by
  obtain ⟨B,u⟩ := h; obtain ⟨C,v⟩ := g
  exact ⟨B+C,fun i => (abs_add_le _ _).trans (add_le_add (u i) (v i))⟩
abbrev BoundedAddition := @exercise_2_3_7_a

theorem splitSample (h : bounded x) (t : sublimit (x+y) a) :
    ∃ b, sublimit x b ∧ sublimit y (a-b) := by
  obtain ⟨φ,m,u⟩ := t
  obtain ⟨b,ψ,n,v⟩ := theorem_2_3_8 (subBound h φ)
  exact ⟨b,⟨_,m.comp n,v⟩,⟨_,m.comp n,
    ((u.comp n.tendsto_atTop).sub v).congr' (Eventually.of_forall fun i => by simp)⟩⟩
theorem exercise_2_3_7_b (h : bounded x) (g : bounded y) : low x + low y ≤ low (x+y) := by
  obtain ⟨b,u,v⟩ := splitSample h (theorem_2_3_4 (exercise_2_3_7_a h g)).2
  linarith [(p077_l50 h).1.2 u,(p077_l50 g).1.2 v]
abbrev SuperadditiveLowerLimit := @exercise_2_3_7_b
theorem exercise_2_3_8_a (h : bounded x) (g : bounded y) : high (x+y) ≤ high x + high y := by
  obtain ⟨b,u,v⟩ := splitSample h (theorem_2_3_4 (exercise_2_3_7_a h g)).1
  linarith [(p077_l50 h).2.2 u,(p077_l50 g).2.2 v]
abbrev SubadditiveUpperLimit := @exercise_2_3_8_a

theorem cancellation :
    bounded (-swing) ∧ low swing + low (-swing) < low (swing + -swing) ∧
    high (swing + -swing) < high swing + high (-swing) := by
  have h : bounded (-swing) := ⟨1,fun i => by simp⟩
  have u : sublimit swing (-1) := ⟨odds,oddsStrict,by
    simpa only [Function.comp_def,swingOdd] using (show Lim (fun _ => -1) (-1) from tendsto_const_nhds)⟩
  have v : sublimit swing 1 := ⟨evens,exercise_2_1_14⟩
  have m : sublimit (-swing) (-1) := ⟨evens,evensStrict,exercise_2_1_14.2.neg⟩
  have n : sublimit (-swing) 1 := ⟨odds,oddsStrict,by
    simpa [Function.comp_def] using example_2_1_3⟩
  have t : Lim (swing + -swing) 0 := by rw [add_neg_cancel]; exact tendsto_const_nhds
  exact ⟨h,by linarith [(p077_l50 h).1.2 m,(p077_l50 p054_l24.1).1.2 u,t.liminf_eq],
    by linarith [(p077_l50 h).2.2 n,(p077_l50 p054_l24.1).2.2 v,t.limsup_eq]⟩
theorem exercise_2_3_7_c : bounded swing ∧ bounded (-swing) ∧
    low swing + low (-swing) < low (swing + -swing) := ⟨p054_l24.1,cancellation.1,cancellation.2.1⟩
abbrev StrictLowerLimitAddition := exercise_2_3_7_c
theorem exercise_2_3_8_b : bounded swing ∧ bounded (-swing) ∧
    high (swing + -swing) < high swing + high (-swing) := ⟨p054_l24.1,cancellation.1,cancellation.2.2⟩
abbrev StrictUpperLimitAddition := exercise_2_3_8_b

theorem exercise_2_3_19 (h : bounded x) (e : 0 < a) :
    ∀ᶠ i in atTop, x i - high x < a ∧ low x - x i < a := by
  filter_upwards [eventually_lt_of_limsup_lt (show high x < high x+a by linarith) (ub h),
    eventually_lt_of_lt_liminf (show low x-a < low x by linarith) (lb h)] with i u v
  constructor <;> linarith
abbrev EventualEnvelopeStrip := @exercise_2_3_19

def ceilingSet (x : Sequence) := {s : ℝ | ∀ r > s, ∀ᶠ i in atTop, x i < r}
theorem exercise_2_3_12_a (h : bounded x) : high x ∈ ceilingSet x :=
  fun _ e => eventually_lt_of_limsup_lt e (ub h)
abbrev UpperLimitIsCeiling := @exercise_2_3_12_a
theorem exercise_2_3_12_b (h : bounded x) (s : a ∈ ceilingSet x) : high x ≤ a := by
  by_contra! e
  obtain ⟨r,u,v⟩ := exists_between e
  exact v.not_ge (limsup_le_of_le (lb h).isCoboundedUnder_le ((s r u).mono fun _ k => k.le))
abbrev CeilingBoundsUpperLimit := @exercise_2_3_12_b
theorem exercise_2_3_12_c (h : bounded x) : high x = sInf (ceilingSet x) :=
  (show IsLeast (ceilingSet x) (high x) from
    ⟨exercise_2_3_12_a h,fun _ => exercise_2_3_12_b h⟩).csInf_eq.symm
abbrev CeilingInfimum := @exercise_2_3_12_c

theorem exercise_2_3_16 (h : bounded x) (l : ℕ) (g : upper x l ∉ x '' Ici l) :
    (∀ j ≥ l, upper x j = upper x l) ∧ high x = upper x l := by
  have e (j : ℕ) (hj : l ≤ j) : upper x j = upper x l := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have d : x j < upper x j := lt_of_le_of_ne (tailBounds h le_rfl).2
        (fun eq => g ⟨j,hj,eq.trans ih⟩)
      have b : upper x j ≤ max (x j) (upper x (j+1)) := by
        apply csSup_le (tailNE ..)
        rintro _ ⟨i,hi,rfl⟩
        rcases (show j ≤ i from hi).eq_or_lt with rfl|k
        · exact le_max_left ..
        · exact le_max_of_le_right (tailBounds h k).2
      rw [← ih]
      exact le_antisymm (falling h (Nat.le_succ _)) ((le_max_iff.mp b).resolve_left d.not_ge)
  exact ⟨e,tendsto_nhds_unique (definition_2_3_1 h).1 (exercise_2_1_19 l e)⟩
abbrev UnattainedCeilingPersists := @exercise_2_3_16

end Lebl.BasicAnalysis1.Chapter02
