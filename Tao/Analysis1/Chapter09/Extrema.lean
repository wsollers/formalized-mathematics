import Tao.Analysis1.Chapter09.Sides
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 251:42-44 One real number dominates all values.
def definition_9_6_1_above (X : Set ℝ) (f : ℝ → ℝ) := ∃ M : ℝ, ∀ x ∈ X, f x ≤ M
abbrev UpperBounded := definition_9_6_1_above

-- 251:44-252:5 The negative of a real number bounds the values below.
def definition_9_6_1_below (X : Set ℝ) (f : ℝ → ℝ) := ∃ M : ℝ, ∀ x ∈ X, -M ≤ f x
abbrev LowerBounded := definition_9_6_1_below

-- 252:5-6 A common magnitude bound need not be specified as positive.
def definition_9_6_1_both (X : Set ℝ) (f : ℝ → ℝ) := ∃ M : ℝ, ∀ x ∈ X, |f x| ≤ M
abbrev BoundedValues := definition_9_6_1_both

-- 252:7-9 Combine separate bounds by taking their maximum.
theorem remark_9_6_2_sides (X : Set ℝ) (f : ℝ → ℝ) :
    BoundedValues X f ↔ UpperBounded X f ∧ LowerBounded X f := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨⟨M,fun x m => (abs_le.mp (h x m)).2⟩,M,fun x m => (abs_le.mp (h x m)).1⟩
  · rintro ⟨⟨u,p⟩,⟨l,q⟩⟩
    exact ⟨max l u,fun x m => abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (q x m),
      (p x m).trans (le_max_right _ _)⟩⟩
abbrev SeparateBounds := remark_9_6_2_sides

-- 252:9-11 Image confinement is equivalent even on the empty domain.
theorem remark_9_6_2_image (X : Set ℝ) (f : ℝ → ℝ) :
    BoundedValues X f ↔ Confined (f '' X) := by
  rw [ConfinedBridge,isBounded_iff_forall_norm_le]
  simp [BoundedValues,definition_9_6_1_both,Real.norm_eq_abs]
abbrev ImageConfinement := remark_9_6_2_image

-- 252:12-14 Identity is unbounded on the line but bounded on the sample segment.
theorem p252_l12 : Continuous (id : ℝ → ℝ) ∧ ¬BoundedValues univ id ∧ BoundedValues (Icc 1 2) id :=
  ⟨IdentityContinuous,by simpa [ImageConfinement] using (RaysEscape 0).2.2.2.2,
    by simpa [ImageConfinement] using (PositiveIntervalBound 1 2).2⟩
abbrev IdentityBounds := p252_l12

theorem reciprocalLarge (M : ℝ) : ∃ x ∈ Ioo (0:ℝ) 1, M < 1/x := by
  have k : ∀ᶠ y : ℝ in 𝓝[>] 0, M < 1/y := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually (eventually_gt_atTop M)
  have p : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := eventually_mem_nhdsWithin
  have q : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  exact ((p.and q).and k).exists

-- 252:15-16 The reciprocal escapes on the open interval but is bounded on the closed one.
theorem p252_l15 :
    ContinuousOn (fun y : ℝ => 1/y) (Ioo 0 1) ∧ ¬BoundedValues (Ioo 0 1) (fun y => 1/y) ∧
    ContinuousOn (fun y : ℝ => 1/y) (Icc 1 2) ∧ BoundedValues (Icc 1 2) (fun y => 1/y) := by
  refine ⟨continuousOn_const.div continuousOn_id (fun _ m => m.1.ne'),?_,
    continuousOn_const.div continuousOn_id (fun _ m => (zero_lt_one.trans_le m.1).ne'),1,?_⟩
  · rintro ⟨M,b⟩
    obtain ⟨x,m,k⟩ := reciprocalLarge M
    exact k.not_ge ((le_abs_self _).trans (b x m))
  · intro y m
    have p := zero_lt_one.trans_le m.1
    rw [abs_of_pos (one_div_pos.mpr p),div_le_iff₀ p,one_mul]
    exact m.1
abbrev ReciprocalBounds := p252_l15

variable {a b : ℝ} {f : ℝ → ℝ}

-- 252:21-28 Choose a zero-based sequence whose magnitudes dominate their indices.
theorem p252_l21 (h : ¬BoundedValues (Icc a b) f) :
    ∃ u : Stream, ∀ i, u i ∈ Icc a b ∧ (i:ℝ) ≤ |f (u i)| := by
  apply Classical.axiomOfChoice (r := fun (i : ℕ) (x : ℝ) => x ∈ Icc a b ∧ (i:ℝ) ≤ |f x|)
  intro i
  by_contra! k
  exact h ⟨i,fun _ m => (k _ m).le⟩
abbrev UnboundedSelection := @p252_l21

-- 252:42-45 Alternatively the supremum of the closed threshold set itself reaches the threshold.
theorem p252_l42 (h : ContinuousOn f (Icc a b)) (n : ℕ)
    (p : {x ∈ Icc a b | (n:ℝ) ≤ |f x|}.Nonempty) :
    sSup {x ∈ Icc a b | (n:ℝ) ≤ |f x|} ∈ {x ∈ Icc a b | (n:ℝ) ≤ |f x|} := by
  have c : IsClosed {x ∈ Icc a b | (n:ℝ) ≤ |f x|} :=
    isClosed_Icc.isClosed_le continuousOn_const h.abs
  exact c.csSup_mem p ⟨b,fun _ m => m.1.2⟩
abbrev CanonicalThresholdWitness := @p252_l42

-- 252:32-34 Strict selectors dominate the unshifted indices.
theorem p252_l32 (u : ℕ → ℕ) (m : StrictMono u) (j : ℕ) : j ≤ u j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (m (Nat.lt_succ_self i)))
abbrev SelectorDominates := p252_l32

-- 252:19-253:6 A compact selection makes the supposed escaping image subsequence bounded.
theorem lemma_9_6_3 (_ab : a < b) (h : ContinuousOn f (Icc a b)) : BoundedValues (Icc a b) f := by
  by_contra u
  obtain ⟨v,m⟩ := p252_l21 u
  obtain ⟨x,hx,k,s,t⟩ := (LineHeineBorel _).mp ⟨isClosed_Icc,(PositiveIntervalBound a b).2⟩ v
    (fun i => (m i).1)
  have l := remark_9_4_8 hx (h _ hx) _ (fun i => (m (k i)).1) t
  obtain ⟨M,_,p⟩ := Chapter06.corollary_6_1_17 _ ⟨_,l⟩
  obtain ⟨j,r⟩ := exists_nat_gt M
  have d : (j:ℝ) ≤ k j := by exact_mod_cast SelectorDominates k s j
  exact r.not_ge (d.trans ((m (k j)).2.trans (p j)))
abbrev SegmentBoundedness := @lemma_9_6_3

-- 253:14-17 A maximizing argument must belong to the domain.
def definition_9_6_5_max (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) := x ∈ X ∧ IsMaxOn f X x
abbrev Maximizes := definition_9_6_5_max

-- 253:17-18 A minimizing argument must belong to the domain.
def definition_9_6_5_min (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) := x ∈ X ∧ IsMinOn f X x
abbrev Minimizes := definition_9_6_5_min

-- 253:19-23 Attained extrema give the corresponding bounds.
theorem remark_9_6_6 (X : Set ℝ) (f : ℝ → ℝ) :
    ((∃ x, Maximizes X f x) → UpperBounded X f) ∧ ((∃ x, Minimizes X f x) → LowerBounded X f) := by
  constructor
  · rintro ⟨x,_,m⟩
    exact ⟨f x,isMaxOn_iff.mp m⟩
  · rintro ⟨x,_,m⟩
    exact ⟨-f x,by simpa using isMinOn_iff.mp m⟩
abbrev AttainedBounds := remark_9_6_6

-- 253:34-254:11 The image is nonempty and bounded, so hitting its real supremum suffices.
theorem p253_l34 (p : a < b) (h : ContinuousOn f (Icc a b)) :
    let E := f '' Icc a b
    E.Nonempty ∧ Confined E ∧ IsLUB E (sSup E) ∧
      ∀ x ∈ Icc a b, f x = sSup E → Maximizes (Icc a b) f x := by
  intro E
  have m : E.Nonempty := (nonempty_Icc.mpr p.le).image f
  have s := (isCompact_Icc.image_of_continuousOn h).isLUB_sSup m
  exact ⟨m,(ImageConfinement _ _).mp (lemma_9_6_3 p h),s,fun x k e =>
    ⟨k,isMaxOn_iff.mpr fun _ l => (s.1 (mem_image_of_mem _ l)).trans e.ge⟩⟩
abbrev TargetMaximum := @p253_l34

-- 254:12-26 Offset i corresponds to the positive denominator i+1.
theorem p254_l12 (p : a < b) (f : ℝ → ℝ) (bnd : BddAbove (f '' Icc a b)) :
    ∃ u : Stream, ∀ i, u i ∈ Icc a b ∧ sSup (f '' Icc a b) - unitFrac i < f (u i) ∧
      f (u i) ≤ sSup (f '' Icc a b) := by
  apply Classical.axiomOfChoice (r := fun (i : ℕ) (x : ℝ) => x ∈ Icc a b ∧
    sSup (f '' Icc a b) - unitFrac i < f x ∧ f x ≤ sSup (f '' Icc a b))
  intro i
  obtain ⟨_,⟨y,m,rfl⟩,k⟩ := exists_lt_of_lt_csSup ((nonempty_Icc.mpr p.le).image f)
    (sub_lt_self _ (fracPos i))
  exact ⟨y,m,k,le_csSup bnd (mem_image_of_mem _ m)⟩
abbrev ApproachMaximum := @p254_l12

-- 253:24-254:47 A converging subsequence reaches the supremum; compactness also gives the minimum.
theorem proposition_9_6_7 (p : a < b) (h : ContinuousOn f (Icc a b)) :
    (∃ x, Maximizes (Icc a b) f x) ∧ ∃ x, Minimizes (Icc a b) f x := by
  obtain ⟨_,_,bnd,suff⟩ := p253_l34 p h
  obtain ⟨u,k⟩ := p254_l12 p f ⟨_,bnd.1⟩
  obtain ⟨x,m,s,t,w⟩ := (LineHeineBorel _).mp ⟨isClosed_Icc,(PositiveIntervalBound a b).2⟩ u
    (fun i => (k i).1)
  let M := sSup (f '' Icc a b)
  have lim : Tendsto (fun j => M-unitFrac j) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).sub (show Tendsto unitFrac atTop (𝓝 0) from UnitFractionLimit)
  have l := remark_9_4_8 m (h _ m) _ (fun i => (k (s i)).1) w
  have r : M ≤ f x := le_of_tendsto_of_tendsto' lim l fun j =>
    (sub_le_sub_left (fracDown (t.id_le j)) M).trans (k (s j)).2.1.le
  exact ⟨⟨x,suff x m ((bnd.1 (mem_image_of_mem _ m)).antisymm r)⟩,
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr p.le) h⟩
abbrev ExtremeValuePrinciple := @proposition_9_6_7

-- 254:48-51 Squaring attains its maximum at two distinct endpoints.
theorem p254_l48 : Maximizes (Icc (-2) 2) (·^2) (-2) ∧ Maximizes (Icc (-2) 2) (·^2) 2 ∧
    (-2:ℝ) ≠ 2 := by
  refine ⟨⟨by norm_num,isMaxOn_iff.mpr ?_⟩,⟨by norm_num,isMaxOn_iff.mpr ?_⟩,by norm_num⟩ <;>
    intro x m <;> nlinarith [mul_nonneg (sub_nonneg.mpr m.1) (sub_nonneg.mpr m.2)]
abbrev NonuniqueMaximum := p254_l48

-- 255:4-13 The least and greatest image elements are the actual infimum and supremum.
theorem p255_l04 (p : a < b) (h : ContinuousOn f (Icc a b)) :
    let E := f '' Icc a b
    IsLeast E (sInf E) ∧ IsGreatest E (sSup E) := by
  have k := isCompact_Icc.image_of_continuousOn h
  have n := (nonempty_Icc.mpr p.le).image f
  exact ⟨k.isLeast_sInf n,k.isGreatest_sSup n⟩
abbrev AttainedImageEnds := @p255_l04

-- 255:21-23 A truncated ramp has a minimum and no maximum on the open interval.
theorem exercise_9_6_1_a : ∃ u : ℝ → ℝ, ContinuousOn u (Ioo 1 2) ∧ BoundedValues (Ioo 1 2) u ∧
    (∃ x, Minimizes (Ioo 1 2) u x) ∧ (¬∃ x, Maximizes (Ioo 1 2) u x) ∧ ¬IsClosed (Ioo (1:ℝ) 2) := by
  refine ⟨fun x => max 1.5 x,by fun_prop,⟨2,fun x m => abs_le.mpr
    ⟨by linarith [le_max_left (1.5:ℝ) x],max_le (by norm_num) m.2.le⟩⟩,
    ⟨1.5,by norm_num,isMinOn_iff.mpr fun y _ => by simp⟩,?_,
    (ClosedIntervalExamples 1 2 (by norm_num)).2.2.2.2.1⟩
  rintro ⟨x,m,k⟩
  obtain ⟨y,l,r⟩ := exists_between (max_lt (show (1.5:ℝ) < 2 by norm_num) m.2)
  exact l.not_ge ((le_max_right _ _).trans (isMaxOn_iff.mp k y
    ⟨m.1.trans ((le_max_right _ _).trans_lt l),r⟩))
abbrev OpenRamp := exercise_9_6_1_a

-- 255:24-25 A translated reciprocal on the unbounded ray has a maximum but no minimum.
theorem exercise_9_6_1_b : ∃ u : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ BoundedValues (Ici 0) u ∧
    (∃ x, Maximizes (Ici 0) u x) ∧ (¬∃ x, Minimizes (Ici 0) u x) ∧ ¬Confined (Ici 0) := by
  have k (x : ℝ) (m : 0 ≤ x) : 1/(x+1) ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < x+1)).mpr (by linarith)
  refine ⟨fun x => 1/(x+1),continuousOn_const.div (by fun_prop)
    (fun y m => by change 0 ≤ y at m; linarith),⟨1,fun x m => ?_⟩,
    ⟨0,le_refl (0:ℝ),isMaxOn_iff.mpr fun y m => by simpa using k y m⟩,?_,(RaysEscape 0).2.1⟩
  · change 0 ≤ x at m
    rw [abs_of_pos (by positivity)]
    exact k _ m
  · rintro ⟨x,m,h⟩
    change 0 ≤ x at m
    exact (one_div_lt_one_div_of_lt (by linarith : 0 < x+1)
      (show x+1 < x+1+1 by linarith)).not_ge (isMinOn_iff.mp h (x+1) (show 0 ≤ x+1 by linarith))
abbrev RayReciprocal := exercise_9_6_1_b

def collapseEnds (x : ℝ) := if x ∈ Ioo (-1:ℝ) 1 then x else 0

-- 255:26-27 Collapse both endpoints to zero, producing exactly the open interval as image.
theorem exercise_9_6_1_c :
    BoundedValues (Icc (-1) 1) collapseEnds ∧ (¬∃ x, Maximizes (Icc (-1) 1) collapseEnds x) ∧
    (¬∃ x, Minimizes (Icc (-1) 1) collapseEnds x) ∧ ¬ContinuousOn collapseEnds (Icc (-1) 1) := by
  have b (x) : collapseEnds x ∈ Ioo (-1:ℝ) 1 := by
    unfold collapseEnds
    split
    · assumption
    · norm_num
  have k : ¬∃ x, Maximizes (Icc (-1) 1) collapseEnds x := by
    rintro ⟨x,_,h⟩
    obtain ⟨y,p,q⟩ := exists_between (b x).2
    have m : y ∈ Ioo (-1:ℝ) 1 := ⟨(b x).1.trans p,q⟩
    exact p.not_ge (by simpa [collapseEnds,m] using isMaxOn_iff.mp h y (Ioo_subset_Icc_self m))
  refine ⟨⟨1,fun x _ => (abs_lt.mpr (b x)).le⟩,k,?_,
    fun h => k (proposition_9_6_7 (by norm_num) h).1⟩
  rintro ⟨x,_,h⟩
  obtain ⟨y,p,q⟩ := exists_between (b x).1
  have m : y ∈ Ioo (-1:ℝ) 1 := ⟨p,q.trans (b x).2⟩
  exact q.not_ge (by simpa [collapseEnds,m] using isMinOn_iff.mp h y (Ioo_subset_Icc_self m))
abbrev ClosedDomainMissingExtrema := exercise_9_6_1_c

-- 255:28-31 Reciprocal extended by zero is unbounded in both directions and not continuous.
theorem exercise_9_6_1_d :
    let u : ℝ → ℝ := fun x => if x = 0 then 0 else 1/x
    ¬UpperBounded (Icc (-1) 1) u ∧ ¬LowerBounded (Icc (-1) 1) u ∧
    ¬ContinuousOn u (Icc (-1) 1) := by
  intro u
  have k : ¬UpperBounded (Icc (-1) 1) u := by
    rintro ⟨M,h⟩
    obtain ⟨x,m,p⟩ := reciprocalLarge M
    exact p.not_ge (by simpa [u,m.1.ne'] using h x ⟨by linarith [m.1],m.2.le⟩)
  refine ⟨k,?_,fun h => k ((SeparateBounds _ _).mp (lemma_9_6_3 (by norm_num) h)).1⟩
  rintro ⟨M,h⟩
  obtain ⟨x,m,p⟩ := reciprocalLarge M
  have q := h (-x) ⟨by linarith [m.2],by linarith [m.1]⟩
  simp [u,m.1.ne'] at q
  exact p.not_ge (by simpa [one_div] using q)
abbrev TwoSidedUnbounded := exercise_9_6_1_d

-- 255:30-31 Missing either extremum rules out the conjunction of segment domain and continuity.
theorem exercise_9_6_1_hint {X : Set ℝ}
    (k : (¬∃ x, Maximizes X f x) ∨ (¬∃ x, Minimizes X f x)) :
    ¬((∃ a b : ℝ, a < b ∧ X = Icc a b) ∧ ContinuousOn f X) := by
  rintro ⟨⟨l,r,p,rfl⟩,h⟩
  have u := proposition_9_6_7 p h
  exact k.elim (fun v => v u.1) (fun v => v u.2)
abbrev MissingExtremumHypotheses := @exercise_9_6_1_hint

end Tao.Analysis1.Chapter09
