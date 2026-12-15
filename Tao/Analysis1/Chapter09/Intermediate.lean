import Tao.Analysis1.Chapter09.Extrema

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology
variable {a b y : ℝ} {f : ℝ → ℝ}

def strictCut (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) := {x ∈ Icc a b | f x < y}

-- 256:9-21 A strict lower endpoint provides a nonempty bounded cut with supremum in the segment.
theorem p256_l10 (p : a < b) (l : f a < y) :
    let E := strictCut a b f y
    E.Nonempty ∧ BddAbove E ∧ sSup E ∈ Icc a b := by
  intro E
  have m : a ∈ E := ⟨left_mem_Icc.mpr p.le,l⟩
  have k : b ∈ upperBounds E := fun _ h => h.1.2
  exact ⟨⟨a,m⟩,⟨b,k⟩,le_csSup ⟨b,k⟩ m,csSup_le ⟨a,m⟩ k⟩
abbrev IntermediateCut := @p256_l10

-- 256:22-35 Approach the supremum from the cut with errors strictly below 1/(i+1).
theorem p256_l22 (p : a < b) (l : f a < y) (h : ContinuousOn f (Icc a b)) :
    let E := strictCut a b f y
    let c := sSup E
    (∃ u : Stream, (∀ i, u i ∈ E ∧ c-unitFrac i < u i ∧ u i ≤ c) ∧ Approaches u c) ∧
      f c ≤ y := by
  intro E c
  obtain ⟨n,k,m⟩ := p256_l10 p l
  choose u r s using fun i => exists_lt_of_lt_csSup n (sub_lt_self _ (fracPos i))
  have w (i) : u i ≤ c := le_csSup k (r i)
  have t : Approaches u c := by
    have low : Tendsto (fun i => c-unitFrac i) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub (show Tendsto unitFrac atTop (𝓝 0) from UnitFractionLimit)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun i => (s i).le) w
  exact ⟨⟨u,fun i => ⟨r i,s i,w i⟩,t⟩,le_of_tendsto
    (remark_9_4_8 m (h _ m) u (fun i => (r i).1) t) (Eventually.of_forall fun i => (r i).2.le)⟩
abbrev IntermediateCutApproach := @p256_l22

-- 256:36-49 The right translates eventually lie outside the cut, forcing the reverse inequality.
theorem p256_l36 (p : a < b) (h : ContinuousOn f (Icc a b)) (l : f a < y) (r : y < f b) :
    ∃ c ∈ Icc a b, f c = y := by
  let c := sSup (strictCut a b f y)
  obtain ⟨_,k,m⟩ := p256_l10 p l
  have low : f c ≤ y := (p256_l22 p l h).2
  have u : c < b := lt_of_le_of_ne m.2 (fun e => r.not_ge (e ▸ low))
  obtain ⟨N,_,w,t,_⟩ := InwardTranslations c b u
  let v (i : ℕ) := c + 1/((N+i:ℕ):ℝ)
  have s (i) : v i ∈ Ioo c b := (w _ (Nat.le_add_right N i)).1
  have d (i) : v i ∈ Icc a b := ⟨m.1.trans (s i).1.le,(s i).2.le⟩
  have q (i) : y ≤ f (v i) := le_of_not_gt fun e =>
    (s i).1.not_ge (le_csSup k ⟨d i,e⟩)
  exact ⟨c,m,low.antisymm (ge_of_tendsto (remark_9_4_8 m (h c m) v d t) (Eventually.of_forall q))⟩
abbrev RightCutApproach := @p256_l36

theorem increasingCrossing (p : a < b) (h : ContinuousOn f (Icc a b))
    (l : f a ≤ y) (r : y ≤ f b) : ∃ c ∈ Icc a b, f c = y := by
  rcases l.eq_or_lt with e|s
  · exact ⟨a,left_mem_Icc.mpr p.le,e⟩
  rcases r.eq_or_lt with e|t
  · exact ⟨b,right_mem_Icc.mpr p.le,e.symm⟩
  exact p256_l36 p h s t

-- 255:37-256:8 Include both orientations and equality at either endpoint.
theorem theorem_9_7_1 (p : a < b) (h : ContinuousOn f (Icc a b))
    (k : (f a ≤ y ∧ y ≤ f b) ∨ (f b ≤ y ∧ y ≤ f a)) : ∃ c ∈ Icc a b, f c = y := by
  rcases k with ⟨l,r⟩|⟨l,r⟩
  · exact increasingCrossing p h l r
  · obtain ⟨c,m,e⟩ := increasingCrossing p h.neg (neg_le_neg r) (neg_le_neg l)
    exact ⟨c,m,neg_injective e⟩
abbrev IntermediateValue := @theorem_9_7_1

def leap (x : ℝ) : ℝ := if x ≤ 0 then -1 else 1

-- 257:4-15 Without continuity a jump can omit zero between opposite endpoints.
theorem p257_l07 : leap (-1) = -1 ∧ leap 1 = 1 ∧
    (¬∃ x ∈ Icc (-1) 1, leap x = 0) ∧ ¬ContinuousOn leap (Icc (-1) 1) := by
  have k : ¬∃ x ∈ Icc (-1) 1, leap x = 0 := by
    rintro ⟨x,_,e⟩
    unfold leap at e
    split at e <;> norm_num at e
  exact ⟨by norm_num [leap],by norm_num [leap],k,fun h =>
    k (theorem_9_7_1 (by norm_num) h (.inl (by norm_num [leap])))⟩
abbrev LeapOmitsZero := p257_l07

-- 257:16-20 The cubic takes the intermediate value zero at exactly three points.
theorem remark_9_7_2 :
    let u : ℝ → ℝ := fun x => x^3-x
    ContinuousOn u (Icc (-2) 2) ∧ u (-2) = -6 ∧ u 2 = 6 ∧
    {x ∈ Icc (-2) 2 | u x = 0} = {-1,0,1} := by
  intro u
  refine ⟨by unfold u; fun_prop,by norm_num [u],by norm_num [u],?_⟩
  ext x
  simp only [mem_setOf_eq,mem_Icc,u,show x^3-x = (x+1)*x*(x-1) by ring,mul_eq_zero,
    mem_insert_iff,mem_singleton_iff]
  grind
abbrev ThreeCubicZeros := remark_9_7_2

-- 257:21-27 The intermediate value argument constructs a square root of two.
theorem remark_9_7_3 : ∃ c ∈ Icc (0:ℝ) 2, c^2 = 2 :=
  theorem_9_7_1 (f := fun x => x^2) (by norm_num) (by fun_prop) (.inl (by norm_num))
abbrev IntermediateSquareRoot := remark_9_7_3

-- 257:21-22 The same argument gives a nonnegative root of every positive integral degree.
theorem remark_9_7_3_general (n : ℕ) (p : 0 < n) (v : ℝ) (q : 0 ≤ v) :
    ∃ c ∈ Icc 0 (v+1), c^n = v := by
  apply theorem_9_7_1 (f := fun x => x^n) (by linarith) (by fun_prop)
  refine .inl ⟨by simpa [zero_pow p.ne'] using q,?_⟩
  exact (show v ≤ v+1 by linarith).trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ v+1 by linarith) (show 1 ≤ n from p))
abbrev IntermediateNthRoot := remark_9_7_3_general

-- 257:36-37 Restrict to the segment between two attained values, allowing coincident arguments.
theorem exercise_9_7_1_hint (h : ContinuousOn f (Icc a b)) {u v : ℝ} (m : u ∈ Icc a b)
    (n : v ∈ Icc a b) (l : f u ≤ y) (r : y ≤ f v) : y ∈ f '' Icc a b := by
  rcases lt_trichotomy u v with p|p|p
  · have s := Icc_subset_Icc m.1 n.2
    obtain ⟨c,k,t⟩ := theorem_9_7_1 p (exercise_9_4_6 h s) (.inl ⟨l,r⟩)
    exact ⟨c,s k,t⟩
  · subst v; exact ⟨u,m,l.antisymm r⟩
  · have s := Icc_subset_Icc n.1 m.2
    obtain ⟨c,k,t⟩ := theorem_9_7_1 p (exercise_9_4_6 h s) (.inr ⟨l,r⟩)
    exact ⟨c,s k,t⟩
abbrev RestrictBetweenExtrema := @exercise_9_7_1_hint

-- 257:36-37 Apply the restriction to arguments attaining the two image ends.
theorem exercise_9_7_1 (p : a < b) (h : ContinuousOn f (Icc a b)) :
    f '' Icc a b = Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) := by
  obtain ⟨⟨⟨u,m,l⟩,lo⟩,⟨⟨v,n,r⟩,hi⟩⟩ := p255_l04 p h
  exact Subset.antisymm (fun _ k => ⟨lo k,hi k⟩)
    (fun _ k => exercise_9_7_1_hint h m n (l.le.trans k.1) (k.2.trans r.ge))
abbrev FullImageProof := @exercise_9_7_1

-- 257:28-34 Every intermediate value occurs and there are no others.
theorem corollary_9_7_4 (p : a < b) (h : ContinuousOn f (Icc a b)) :
    let E := f '' Icc a b
    (∀ t ∈ Icc (sInf E) (sSup E), ∃ c ∈ Icc a b, f c = t) ∧ E = Icc (sInf E) (sSup E) :=
  ⟨fun _ m => (exercise_9_7_1 p h).symm.subset m,exercise_9_7_1 p h⟩
abbrev ContinuousSegmentImage := @corollary_9_7_4

-- 257:40-41 Subtracting the identity gives opposite weak endpoint signs.
theorem exercise_9_7_2_hint (k : MapsTo f (Icc 0 1) (Icc 0 1)) :
    f 1 - 1 ≤ 0 ∧ 0 ≤ f 0 - 0 :=
  ⟨sub_nonpos.mpr (k (right_mem_Icc.mpr zero_le_one)).2,sub_nonneg.mpr (k (left_mem_Icc.mpr zero_le_one)).1⟩
abbrev FixedPointSigns := @exercise_9_7_2_hint

-- 257:38-258:5 A continuous interval self-map has a fixed point.
theorem exercise_9_7_2 (k : MapsTo f (Icc 0 1) (Icc 0 1)) (h : ContinuousOn f (Icc 0 1)) :
    ∃ x ∈ Icc 0 1, f x = x := by
  obtain ⟨x,m,s⟩ := theorem_9_7_1 zero_lt_one (h.sub continuousOn_id) (.inr (exercise_9_7_2_hint k))
  exact ⟨x,m,sub_eq_zero.mp s⟩
abbrev UnitFixedPoint := @exercise_9_7_2

end Tao.Analysis1.Chapter09
