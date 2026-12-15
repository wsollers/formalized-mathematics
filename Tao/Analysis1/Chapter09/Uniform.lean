import Tao.Analysis1.Chapter09.Extrema

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

variable {X Y Z : Set ℝ} {f g : ℝ → ℝ}

-- 260:33-42 Continuity on the open segment does not bound reciprocals.
theorem p260_l37 : ContinuousOn (fun x : ℝ => 1/x) (Ioo 0 2) ∧
    ¬BoundedValues (Ioo 0 2) (fun x => 1/x) := by
  refine ⟨continuousOn_const.div continuousOn_id (fun _ m => m.1.ne'),?_⟩
  rintro ⟨M,h⟩
  obtain ⟨x,m,k⟩ := reciprocalLarge M
  exact k.not_ge ((le_abs_self _).trans (h x ⟨m.1,m.2.trans (by norm_num)⟩))
abbrev OpenSegmentReciprocal := p260_l37

-- 260:43-261:5 A pointwise stability interval controls all domain values inside it.
theorem p260_l43 {x : ℝ} (m : x ∈ X) (h : ContinuousWithinAt f X x) (e : ℝ) (p : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ X ∩ Ioo (x-d) (x+d), |f y-f x| ≤ e := by
  obtain ⟨d,q,k⟩ := (proposition_9_4_7_c m).mp h e p
  exact ⟨d,q,fun y j => (k y j.1 (abs_lt.mpr (by constructor <;> linarith [j.2.1,j.2.2]))).le⟩
abbrev StabilityInterval := @p260_l43

-- 261:6-16 The two lower endpoints belong to the weak input balls and attain the upper output bounds.
theorem example_9_9_1_counterexample :
    (10/11:ℝ) ∈ Ioo 0 2 ∧ |(10/11:ℝ)-1| ≤ 1/11 ∧ ¬(10/11:ℝ) < 10/11 ∧
    ¬(1:ℝ)/(10/11) < 11/10 ∧ (10/101:ℝ) ∈ Ioo 0 2 ∧ |(10/101:ℝ)-0.1| ≤ 1/1010 ∧
    ¬(10/101:ℝ) < 10/101 ∧ ¬(1:ℝ)/(10/101) < 10.1 := by norm_num
abbrev StabilityEndpointObstruction := example_9_9_1_counterexample

-- 261:6-20 Close the endpoint inequalities; the proposed radii still work.
theorem example_9_9_1_corrected (x : ℝ) :
    (|x-1| ≤ 1/11 → x ∈ Icc (10/11) (12/11) ∧ 1/x ∈ Icc (11/12) (11/10) ∧
      |1/x-1| ≤ 0.1) ∧
    (|x-0.1| ≤ 1/1010 → x ∈ Icc (10/101) (102/1010) ∧ 9.901 < 1/x ∧ 1/x ≤ 10.1 ∧
      |1/x-10| ≤ 0.1) := by
  constructor
  · intro k
    rw [abs_le] at k
    have p : 0 < x := by linarith
    have u : 11/12 ≤ 1/x := (le_div_iff₀ p).mpr (by linarith)
    have v : 1/x ≤ 11/10 := (div_le_iff₀ p).mpr (by linarith)
    exact ⟨⟨by linarith,by linarith⟩,⟨u,v⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · intro k
    rw [abs_le] at k
    have p : 0 < x := by linarith
    have u : 9.901 < 1/x := (lt_div_iff₀ p).mpr (by linarith)
    have v : 1/x ≤ 10.1 := (div_le_iff₀ p).mpr (by linarith)
    exact ⟨⟨by linarith,by linarith⟩,u,v,abs_le.mpr ⟨by linarith,by linarith⟩⟩
abbrev ReciprocalStability := example_9_9_1_corrected

-- 261:17-20 Any larger symmetric radius fails at some point left of the center.
theorem p261_l17 (x d : ℝ) (p : x ∈ Ioo (0:ℝ) 2) (h : 0 < d)
    (k : ∀ y ∈ Ioo (0:ℝ) 2, |y-x| ≤ d → |1/y-1/x| ≤ 0.1) :
    d ≤ x - 1/(1/x+0.1) := by
  by_contra! l
  have a := p.1
  have u : 0 < 1/x+0.1 := by positivity
  have v : 1/(1/x+0.1) < x := by
    rw [div_lt_iff₀ u,mul_add,mul_one_div,div_self a.ne']
    linarith
  obtain ⟨y,b,c⟩ := exists_between (show max 0 (x-d) < 1/(1/x+0.1) from
    max_lt (by positivity) (by linarith))
  have yp := (le_max_left _ _).trans_lt b
  have w := (abs_le.mp (k y ⟨yp,c.trans (v.trans p.2)⟩
    (abs_le.mpr (by constructor <;> linarith [(le_max_right _ _).trans_lt b])))).2
  have := (lt_div_iff₀ yp).mpr (show (1/x+0.1)*y < 1 by linarith [(lt_div_iff₀ u).mp c])
  linarith
abbrev SharpStabilityRadius := p261_l17

-- 261:17-20 The two sufficient radii are also the largest possible symmetric radii.
theorem p261_l18 (d : ℝ) (p : 0 < d) :
    ((∀ y ∈ Ioo (0:ℝ) 2, |y-1| ≤ d → |1/y-1| ≤ 0.1) ↔ d ≤ 1/11) ∧
    ((∀ y ∈ Ioo (0:ℝ) 2, |y-0.1| ≤ d → |1/y-10| ≤ 0.1) ↔ d ≤ 1/1010) := by
  refine ⟨⟨fun k => ?_,fun h y _ t => ((ReciprocalStability y).1 (t.trans h)).2.2⟩,
    ⟨fun k => ?_,fun h y _ t => ((ReciprocalStability y).2 (t.trans h)).2.2.2⟩⟩
  · have b := SharpStabilityRadius 1 d (by norm_num) p (by simpa using k)
    rwa [show (1:ℝ) - 1/(1/1+0.1) = 1/11 by norm_num] at b
  · have b := SharpStabilityRadius 0.1 d (by norm_num) p
      (by rw [show (1:ℝ)/0.1 = 10 by norm_num]; exact k)
    rwa [show (0.1:ℝ) - 1/(1/0.1+0.1) = 1/1010 by norm_num] at b
abbrev OptimalReciprocalRadii := p261_l18

-- 261:21-30 Doubling has a common radius of 0.05 at both sample centers and everywhere else.
theorem p261_l23 (x y : ℝ) (p : |x-y| ≤ 0.05) : |2*x-2*y| ≤ 0.1 := by
  rw [abs_le] at p ⊢
  constructor <;> linarith
abbrev DoubleStability := p261_l23

-- 261:31-34 The same positive radius works for every pair, with both inequalities weak.
def definition_9_9_2 (X : Set ℝ) (f : ℝ → ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ d → |f x-f y| ≤ e
abbrev CommonRadius := definition_9_9_2

-- 261:31-34 The common weak test is exactly metric uniform continuity on the given subset.
theorem definition_9_9_2_iff : CommonRadius X f ↔ UniformContinuousOn f X := by
  simp only [CommonRadius,definition_9_9_2,Metric.uniformContinuousOn_iff_le,Real.dist_eq]
abbrev CommonRadiusBridge := @definition_9_9_2_iff

-- 261:28-30 Halving every tolerance proves the full uniform assertion for doubling.
theorem p261_l29 : CommonRadius (Ioo 0 2) (fun x => 2*x) := by
  intro e p
  refine ⟨e/2,half_pos p,fun x _ y _ k => ?_⟩
  rw [abs_le] at k ⊢
  constructor <;> linarith
abbrev UniformDoubling := p261_l29

-- 261:35-262:6 Specialize a common radius at each chosen center.
theorem remark_9_9_3 (h : CommonRadius X f) : ContinuousOn f X := by
  intro x m
  apply (proposition_9_4_7_d m).mpr
  intro e p
  obtain ⟨d,q,k⟩ := h e p
  exact ⟨d,q,fun y n => k y n x m⟩
abbrev CommonImpliesPointwise := @remark_9_9_3

-- 262:21-28 Every integer label from m onward must pass the same positive budget.
def definition_9_9_5_close (m : ℤ) (a b : RealFrom m) (e : ℝ) :=
  0 < e ∧ ∀ i, |a i-b i| ≤ e
abbrev PairClose := @definition_9_9_5_close

-- 262:28-34 A common cutoff may be the first allowed label.
def definition_9_9_5_tail (m : ℤ) (a b : RealFrom m) (e : ℝ) :=
  0 < e ∧ ∃ N : Set.Ici m, ∀ i ≥ N, |a i-b i| ≤ e
abbrev PairTailClose := @definition_9_9_5_tail

-- 262:34-39 Neither sequence needs to be Cauchy or bounded.
def definition_9_9_5 (m : ℤ) (a b : RealFrom m) :=
  ∀ e : ℝ, 0 < e → PairTailClose m a b e
abbrev EquivalentFrom := definition_9_9_5

-- 262:28-34 Restrict both functions to precisely the tail selected by the integer cutoff.
theorem definition_9_9_5_tail_iff (m : ℤ) (a b : RealFrom m) (e : ℝ) :
    PairTailClose m a b e ↔ ∃ N : Set.Ici m, PairClose N.val
      (fun i => a ⟨i,(show m ≤ i.val from le_trans N.property i.property)⟩) (fun i => b ⟨i,(show m ≤ i.val from le_trans N.property i.property)⟩) e := by
  constructor
  · rintro ⟨p,N,k⟩
    exact ⟨N,p,fun i => k ⟨i.val,(show m ≤ i.val from le_trans N.property i.property)⟩ i.property⟩
  · rintro ⟨N,p,k⟩
    exact ⟨p,N,fun i h => k ⟨i,h⟩⟩
abbrev PairTailRestriction := definition_9_9_5_tail_iff

-- 262:40-42 A smaller rational tolerance gives the arbitrary real tolerance.
theorem remark_9_9_6 (m : ℤ) (a b : RealFrom m) :
    EquivalentFrom m a b ↔ ∀ q : ℚ, 0 < q → PairTailClose m a b q := by
  refine ⟨fun h q p => h q (by exact_mod_cast p),fun h e p => ?_⟩
  obtain ⟨q,u,v⟩ := Chapter05.DenseRationals 0 e p
  obtain ⟨_,N,k⟩ := h q (by exact_mod_cast u)
  exact ⟨p,N,fun i l => (k i l).trans v.le⟩
abbrev RationalPairBudgets := remark_9_9_6

def paired (a b : Stream) := ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ i ≥ N, |a i-b i| ≤ e

-- 262:21-39 Passing to offsets preserves both labels and all eventual bounds.
theorem definition_9_9_5_offsets (m : ℤ) (a b : RealFrom m) :
    EquivalentFrom m a b ↔ paired (offsets m a) (offsets m b) := by
  constructor
  · intro h e p
    obtain ⟨_,N,k⟩ := h e p
    obtain ⟨j,rfl⟩ := (Chapter05.SequenceLabels m).surjective N
    exact ⟨j,fun i l => k _ ((labelOrder m j i).mpr l)⟩
  · intro h e p
    obtain ⟨N,k⟩ := h e p
    refine ⟨p,Chapter05.SequenceLabels m N,fun i l => ?_⟩
    obtain ⟨j,rfl⟩ := (Chapter05.SequenceLabels m).surjective i
    exact k _ ((labelOrder m N j).mp l)
abbrev PairOffsets := definition_9_9_5_offsets

-- 266:8-8 The tail budget of the difference from zero is unchanged.
theorem exercise_9_9_1 (a b : Stream) :
    paired a b ↔ Approaches (fun i => a i-b i) 0 := by
  simp only [paired,WeakLimitCriterion,sub_zero]
abbrev PairDifference := exercise_9_9_1

-- 262:45-52 Apply this identity at the specified starting label one.
theorem lemma_9_9_7 (a b : RealFrom 1) :
    EquivalentFrom 1 a b ↔ Approaches (offsets 1 (fun i => a i-b i)) 0 :=
  (PairOffsets 1 a b).trans (PairDifference _ _)
abbrev OneBasedDifference := lemma_9_9_7

-- 263:9-15 Test every pair of streams in the domain from index zero.
def proposition_9_9_8_b (X : Set ℝ) (f : ℝ → ℝ) := ∀ a b : Stream,
  (∀ i, a i ∈ X) → (∀ i, b i ∈ X) → paired a b → paired (f ∘ a) (f ∘ b)
abbrev PreservesPairs := proposition_9_9_8_b

-- 266:9-10 Choose pairs at reciprocal radii directly from a failed common tolerance.
theorem exercise_9_9_2_hint (h : ¬CommonRadius X f) :
    ∃ a b : Stream, (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ X) ∧ paired a b ∧ ¬paired (f ∘ a) (f ∘ b) := by
  unfold CommonRadius definition_9_9_2 at h
  push Not at h
  obtain ⟨e,p,k⟩ := h
  have bad (i : ℕ) : ∃ x y, x ∈ X ∧ y ∈ X ∧ |x-y| ≤ unitFrac i ∧ e < |f x-f y| := by
    obtain ⟨x,m,y,n,l,u⟩ := k (unitFrac i) (fracPos i)
    exact ⟨x,y,m,n,l,u⟩
  choose a b s t l u using bad
  refine ⟨a,b,s,t,?_,?_⟩
  · intro d q
    obtain ⟨N,w⟩ := (WeakLimitCriterion _ _).mp UnitFractionLimit d q
    exact ⟨N,fun i r => (l i).trans (by simpa [abs_of_pos (fracPos i)] using w i r)⟩
  · intro v
    obtain ⟨N,w⟩ := v e p
    exact (u N).not_ge (w N le_rfl)
abbrev FailedPairSelection := @exercise_9_9_2_hint

-- 266:9-10 Use only eventual pair estimates, not the difference-limit lemma.
theorem exercise_9_9_2 : CommonRadius X f ↔ PreservesPairs X f := by
  constructor
  · intro h a b m n k e p
    obtain ⟨d,q,w⟩ := h e p
    obtain ⟨N,u⟩ := k d q
    exact ⟨N,fun i l => w _ (m i) _ (n i) (u i l)⟩
  · intro h
    by_contra v
    obtain ⟨a,b,m,n,k,l⟩ := exercise_9_9_2_hint v
    exact l (h a b m n k)
abbrev CommonRadiusPairProof := @exercise_9_9_2

-- 263:6-16 Uniform continuity is precisely preservation of asymptotically close pairs.
abbrev proposition_9_9_8 := @exercise_9_9_2
abbrev UniformPairTest := @proposition_9_9_8

-- 263:17-28 Ordinary convergence pairs the stream with a constant.
theorem remark_9_9_9 (a : Stream) (x : ℝ) : Approaches a x ↔ paired a (fun _ => x) :=
  WeakLimitCriterion a x
abbrev ConstantPair := remark_9_9_9

-- 266:19-22 Compose radii in reverse order and retain the indicated codomain.
theorem exercise_9_9_6 (m : MapsTo f X Y) (n : MapsTo g Y Z) (h : CommonRadius X f)
    (k : CommonRadius Y g) : MapsTo (g ∘ f) X Z ∧ CommonRadius X (g ∘ f) := by
  refine ⟨n.comp m,fun e p => ?_⟩
  obtain ⟨d,q,w⟩ := k e p
  obtain ⟨r,u,v⟩ := h d q
  exact ⟨r,u,fun x s y t l => w _ (m s) _ (m t) (v x s y t l)⟩
abbrev UniformComposition := @exercise_9_9_6

end Tao.Analysis1.Chapter09
