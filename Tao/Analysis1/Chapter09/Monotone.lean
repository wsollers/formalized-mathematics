import Tao.Analysis1.Chapter09.Intermediate

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Function

-- 258:11-14 Nondecreasing maps need only be tested on strictly ordered inputs.
theorem definition_9_8_1_increasing (X : Set ℝ) (f : ℝ → ℝ) :
    MonotoneOn f X ↔ ∀ x ∈ X, ∀ y ∈ X, x < y → f x ≤ f y := by
  refine ⟨fun h _ m _ n l => h m n l.le,fun h x m y n l => ?_⟩
  exact l.eq_or_lt.elim (fun e => (congrArg f e).le) (h x m y n)
abbrev IncreasingCriterion := definition_9_8_1_increasing

-- 258:13-14 Strict increase compares the same pairs strictly.
abbrev definition_9_8_1_strict_inc (X : Set ℝ) (f : ℝ → ℝ) := StrictMonoOn f X
abbrev StrictlyIncreasingOn := definition_9_8_1_strict_inc

-- 258:15-17 Nonincreasing maps likewise need only strict input tests.
theorem definition_9_8_1_decreasing (X : Set ℝ) (f : ℝ → ℝ) :
    AntitoneOn f X ↔ ∀ x ∈ X, ∀ y ∈ X, x < y → f y ≤ f x := by
  refine ⟨fun h _ m _ n l => h m n l.le,fun h x m y n l => ?_⟩
  exact l.eq_or_lt.elim (fun e => (congrArg f e).ge) (h x m y n)
abbrev DecreasingCriterion := definition_9_8_1_decreasing

-- 258:15-17 Strict decrease reverses strict order.
abbrev definition_9_8_1_strict_dec (X : Set ℝ) (f : ℝ → ℝ) := StrictAntiOn f X
abbrev StrictlyDecreasingOn := definition_9_8_1_strict_dec

-- 258:18-19 Either weak orientation is allowed.
def definition_9_8_1 (X : Set ℝ) (f : ℝ → ℝ) := MonotoneOn f X ∨ AntitoneOn f X
abbrev OrderedOn := definition_9_8_1

-- 258:19-20 Either strict orientation is allowed.
def definition_9_8_1_strict (X : Set ℝ) (f : ℝ → ℝ) := StrictMonoOn f X ∨ StrictAntiOn f X
abbrev StrictlyOrderedOn := definition_9_8_1_strict

variable {X Y : Set ℝ} {f g : ℝ → ℝ} {a b : ℝ}

-- 258:26-27 Strict monotonicity implies weak monotonicity.
theorem examples_9_8_2_strict (h : StrictlyOrderedOn X f) : OrderedOn X f :=
  h.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn
abbrev ForgetStrictness := @examples_9_8_2_strict

-- 258:21-25 Squaring has opposite strict orientations on the rays and neither on the line.
theorem examples_9_8_2_square :
    StrictMonoOn (fun x : ℝ => x^2) (Ici 0) ∧ StrictAntiOn (fun x : ℝ => x^2) (Iic 0) ∧
    ¬OrderedOn univ (·^2) ∧ ¬StrictlyOrderedOn univ (·^2) := by
  have k : ¬OrderedOn univ (·^2) := by
    rintro (h|h)
    · have p := h (mem_univ (-1)) (mem_univ 0) (by norm_num)
      norm_num at p
    · have p := h (mem_univ 0) (mem_univ 1) (by norm_num)
      norm_num at p
  refine ⟨fun _ m _ _ h => pow_lt_pow_left₀ h m (by decide),?_,k,fun h => k (examples_9_8_2_strict h)⟩
  intro x _ y n l
  change y ≤ 0 at n
  nlinarith [mul_pos (sub_pos.mpr l) (show 0 < -x-y by linarith)]
abbrev SquareOrientations := examples_9_8_2_square

-- 258:28-31 Six is weakly ordered both ways, and strictly ordered exactly on subsingletons.
theorem examples_9_8_2_constant (X : Set ℝ) :
    MonotoneOn (fun _ : ℝ => (6:ℝ)) X ∧ AntitoneOn (fun _ : ℝ => (6:ℝ)) X ∧
    (StrictlyOrderedOn X (fun _ => 6) ↔ X.Subsingleton) := by
  refine ⟨fun _ _ _ _ _ => le_rfl,fun _ _ _ _ _ => le_rfl,?_,?_⟩
  · intro h _ m _ n
    exact h.elim (fun k => k.injOn m n rfl) (fun k => k.injOn m n rfl)
  · exact fun h => .inl fun _ m _ n p => (p.ne (h m n)).elim
abbrev ConstantOrientations := examples_9_8_2_constant

-- 258:32-40 Neither continuity nor monotonicity entails the other.
theorem p258_l32 : (Continuous (fun x : ℝ => x^2) ∧ ¬OrderedOn univ (·^2)) ∧
    (MonotoneOn leap (Icc (-1) 1) ∧ ¬ContinuousOn leap (Icc (-1) 1)) := by
  refine ⟨⟨by fun_prop,SquareOrientations.2.2.1⟩,?_,LeapOmitsZero.2.2.2⟩
  intro x _ y _ l
  unfold leap
  split_ifs <;> linarith
abbrev IndependentContinuityOrder := p258_l32

-- 259:21-23 Endpoints attain both extrema in either weak or strict orientation.
theorem exercise_9_8_1 (p : a < b) (h : OrderedOn (Icc a b) f ∨ StrictlyOrderedOn (Icc a b) f) :
    (Minimizes (Icc a b) f a ∧ Maximizes (Icc a b) f b) ∨
    (Maximizes (Icc a b) f a ∧ Minimizes (Icc a b) f b) := by
  have l := left_mem_Icc.mpr p.le
  have r := right_mem_Icc.mpr p.le
  rcases h.elim id examples_9_8_2_strict with k|k
  · exact .inl ⟨⟨l,isMinOn_iff.mpr fun _ m => k l m m.1⟩,r,isMaxOn_iff.mpr fun _ m => k m r m.2⟩
  · exact .inr ⟨⟨l,isMaxOn_iff.mpr fun _ m => k l m m.1⟩,r,isMinOn_iff.mpr fun _ m => k m r m.2⟩
abbrev MonotoneExtrema := @exercise_9_8_1

def strictLeap (x : ℝ) := x + leap x

-- 259:24-27 Add identity to the jump; even strict increase can skip zero.
theorem exercise_9_8_2 : StrictMonoOn strictLeap (Icc (-1) 1) ∧
    MonotoneOn strictLeap (Icc (-1) 1) ∧ strictLeap (-1) < 0 ∧ 0 < strictLeap 1 ∧
    (0:ℝ) ∉ strictLeap '' Icc (-1) 1 := by
  have k : StrictMonoOn strictLeap (Icc (-1) 1) :=
    fun _ m _ n l => add_lt_add_of_lt_of_le l (IndependentContinuityOrder.2.1 m n l.le)
  refine ⟨k,k.monotoneOn,by norm_num [strictLeap,leap],by norm_num [strictLeap,leap],?_⟩
  rintro ⟨x,_,e⟩
  unfold strictLeap leap at e
  split at e <;> linarith
abbrev StrictLeapSkipsZero := exercise_9_8_2

-- 259:30-34 An inversion with increasing endpoints gives repeated values by the intermediate value theorem.
theorem exercise_9_8_3_hint (p : a < b) (h : ContinuousOn f (Icc a b)) (i : InjOn f (Icc a b))
    (l : f a < f b) : StrictMonoOn f (Icc a b) := by
  intro x m y n d
  by_contra! bad
  have A := left_mem_Icc.mpr p.le
  rcases le_total (f a) (f y) with s|s
  · rcases m.1.eq_or_lt with e|e
    · subst x
      exact d.ne (i A n (s.antisymm bad))
    have sub := Icc_subset_Icc (le_refl a) m.2
    obtain ⟨z,k,v⟩ := theorem_9_7_1 e (exercise_9_4_6 h sub) (.inl ⟨s,bad⟩)
    exact d.not_ge ((i (sub k) n v) ▸ k.2 : y ≤ x)
  · have w : y < b := lt_of_le_of_ne n.2 (by rintro rfl; exact l.not_ge s)
    have sub := Icc_subset_Icc n.1 (le_refl b)
    obtain ⟨z,k,v⟩ := theorem_9_7_1 w (exercise_9_4_6 h sub) (.inl ⟨s,l.le⟩)
    exact (m.1.trans_lt d).not_ge ((i (sub k) A v) ▸ k.1 : y ≤ a)
abbrev NoIntermediateInversion := @exercise_9_8_3_hint

-- 259:28-34 Rule out equal ends by injectivity and reverse the other orientation by negation.
theorem exercise_9_8_3 (p : a < b) (h : ContinuousOn f (Icc a b)) (i : InjOn f (Icc a b)) :
    StrictlyOrderedOn (Icc a b) f := by
  rcases lt_trichotomy (f a) (f b) with l|l|l
  · exact .inl (exercise_9_8_3_hint p h i l)
  · exact (p.ne (i (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) l)).elim
  · have k := exercise_9_8_3_hint p h.neg
      (fun _ m _ n e => i m n (neg_injective e)) (neg_lt_neg l)
    exact .inr fun _ m _ n d => neg_lt_neg_iff.mp (k m n d)
abbrev InjectiveContinuousOrder := @exercise_9_8_3

-- 259:35-37 Minimize image separation on the compact part at distance at least epsilon.
theorem exercise_9_8_4_hint (c : IsCompact X) (h : ContinuousOn f X) (i : InjOn f X)
    (m : MapsTo g Y X) (r : RightInvOn g f Y) : ContinuousOn g Y := by
  intro y n
  apply (proposition_9_4_7_c n).mpr
  intro e p
  let D := {x ∈ X | e ≤ |x-g y|}
  have s : D ⊆ X := fun _ k => k.1
  have d : IsCompact D := c.of_isClosed_subset (c.isClosed.isClosed_le continuousOn_const
    (by fun_prop : ContinuousOn (fun x => |x-g y|) X)) s
  by_cases b : D.Nonempty
  · obtain ⟨z,k,u⟩ := d.exists_isMinOn b (((h.mono s).sub continuousOn_const).abs :
      ContinuousOn (fun x => |f x-y|) D)
    have l : f z ≠ y := by
      intro eq
      have w := i (s k) (m n) (eq.trans (r n).symm)
      exact p.not_ge (by simpa [w] using k.2)
    refine ⟨|f z-y|,abs_pos.mpr (sub_ne_zero.mpr l),fun x j t => ?_⟩
    by_contra! v
    have w := isMinOn_iff.mp u (g x) ⟨m j,v⟩
    exact t.not_ge (by simpa [r j] using w)
  · exact ⟨1,one_pos,fun x j _ => lt_of_not_ge fun k => b ⟨g x,m j,k⟩⟩
abbrev InverseEpsilonTest := @exercise_9_8_4_hint

-- 259:35-37 Construct the inverse on the exact endpoint range.
theorem exercise_9_8_4 (p : a < b) (h : ContinuousOn f (Icc a b)) (k : StrictMonoOn f (Icc a b)) :
    BijOn f (Icc a b) (Icc (f a) (f b)) ∧ ∃ g : ℝ → ℝ,
      MapsTo g (Icc (f a) (f b)) (Icc a b) ∧ InvOn g f (Icc a b) (Icc (f a) (f b)) ∧
      ContinuousOn g (Icc (f a) (f b)) ∧ StrictMonoOn g (Icc (f a) (f b)) := by
  have B : BijOn f (Icc a b) (Icc (f a) (f b)) :=
    (h.image_Icc_of_monotoneOn p.le k.monotoneOn) ▸ k.injOn.bijOn_image
  have R := B.invOn_invFunOn
  have M := (Set.BijOn.symm R.symm B).mapsTo
  refine ⟨B,_,M,R,exercise_9_8_4_hint isCompact_Icc h k.injOn M R.2,?_⟩
  intro x m y n l
  exact lt_of_not_ge fun e => l.not_ge (by simpa [R.2 n,R.2 m] using k.monotoneOn (M n) (M m) e)
abbrev IncreasingInverseProof := @exercise_9_8_4

-- 259:6-10 A continuous strictly increasing segment map has a continuous increasing inverse.
abbrev proposition_9_8_3 := @exercise_9_8_4
abbrev IncreasingInverse := @proposition_9_8_3

-- 259:37-38 Without continuity there need not be surjectivity onto the endpoint interval.
theorem exercise_9_8_4_jump : StrictMonoOn strictLeap (Icc (-1) 1) ∧
    ¬ContinuousOn strictLeap (Icc (-1) 1) ∧
    ¬BijOn strictLeap (Icc (-1) 1) (Icc (strictLeap (-1)) (strictLeap 1)) := by
  obtain ⟨s,_,l,r,k⟩ := StrictLeapSkipsZero
  exact ⟨s,fun h => k (theorem_9_7_1 (by norm_num) h (.inl ⟨l.le,r.le⟩)),
    fun b => k (b.surjOn ⟨l.le,r.le⟩)⟩
abbrev InverseNeedsContinuity := exercise_9_8_4_jump

-- 259:38-38 A constant continuous nondecreasing map need not be injective.
theorem exercise_9_8_4_constant :
    let u : ℝ → ℝ := fun _ => 6
    ContinuousOn u (Icc 0 1) ∧ MonotoneOn u (Icc 0 1) ∧ ¬BijOn u (Icc 0 1) (Icc (u 0) (u 1)) :=
  ⟨continuousOn_const,(ConstantOrientations _).1,fun b =>
    zero_ne_one (b.injOn (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) rfl)⟩
abbrev InverseNeedsStrictness := exercise_9_8_4_constant

-- 259:38-40 For decreasing maps reverse the target endpoints and the inverse order.
theorem exercise_9_8_4_decreasing (p : a < b) (h : ContinuousOn f (Icc a b))
    (k : StrictAntiOn f (Icc a b)) :
    BijOn f (Icc a b) (Icc (f b) (f a)) ∧ ∃ g : ℝ → ℝ,
      MapsTo g (Icc (f b) (f a)) (Icc a b) ∧ InvOn g f (Icc a b) (Icc (f b) (f a)) ∧
      ContinuousOn g (Icc (f b) (f a)) ∧ StrictAntiOn g (Icc (f b) (f a)) := by
  have B : BijOn f (Icc a b) (Icc (f b) (f a)) :=
    (h.image_Icc_of_antitoneOn p.le k.antitoneOn) ▸ k.injOn.bijOn_image
  have R := B.invOn_invFunOn
  have M := (Set.BijOn.symm R.symm B).mapsTo
  refine ⟨B,_,M,R,exercise_9_8_4_hint isCompact_Icc h k.injOn M R.2,?_⟩
  intro x m y n l
  exact lt_of_not_ge fun e => l.not_ge (by simpa [R.2 n,R.2 m] using k.antitoneOn (M m) (M n) e)
abbrev DecreasingInverse := @exercise_9_8_4_decreasing

-- 259:13-17 Positive integral powers have the claimed bijection and continuous inverse.
theorem example_9_8_4 (n : ℕ) (p : 0 < n) (R : ℝ) (q : 0 < R) :
    StrictMonoOn (fun x : ℝ => x^n) (Icc 0 R) ∧ BijOn (·^n) (Icc 0 R) (Icc 0 (R^n)) ∧
    ∃ g : ℝ → ℝ, MapsTo g (Icc 0 (R^n)) (Icc 0 R) ∧ InvOn g (·^n) (Icc 0 R) (Icc 0 (R^n)) ∧
      ContinuousOn g (Icc 0 (R^n)) ∧ StrictMonoOn g (Icc 0 (R^n)) := by
  have k : StrictMonoOn (fun x : ℝ => x^n) (Icc 0 R) := fun _ m _ _ l => pow_lt_pow_left₀ l m.1 p.ne'
  exact ⟨k,by simpa [zero_pow p.ne'] using exercise_9_8_4 q (by fun_prop) k⟩
abbrev SegmentPowerInverse := example_9_8_4

-- 259:17-19 For R less than one the indicated inverse need not cover all of [0,R].
theorem example_9_8_4_counterexample :
    (0:ℝ) < 1/2 ∧ (0:ℕ) < 2 ∧ (1/2:ℝ) ∈ Icc 0 (1/2:ℝ) ∧
    (1/2:ℝ) ∉ Icc 0 ((1/2:ℝ)^2) ∧ ¬∃ x ∈ Icc (0:ℝ) (1/2), x^2 = 1/2 := by
  refine ⟨by norm_num,by decide,by norm_num,by norm_num,?_⟩
  rintro ⟨x,m,t⟩
  nlinarith [mul_nonneg m.1 (sub_nonneg.mpr m.2)]
abbrev RootRangeObstruction := example_9_8_4_counterexample

-- 259:17-19 Evaluate the inverse on its actual domain to construct the unique bounded root.
theorem example_9_8_4_corrected (n : ℕ) (p : 0 < n) (R : ℝ) (q : 0 < R)
    (x : ℝ) (m : x ∈ Icc 0 (R^n)) : ∃! y, y ∈ Icc 0 R ∧ y^n = x := by
  obtain ⟨_,b,g,s,k,_⟩ := SegmentPowerInverse n p R q
  exact ⟨g x,⟨s m,k.2 m⟩,fun _ h => b.injOn h.1 (s m) (h.2.trans (k.2 m).symm)⟩
abbrev RootByInversion := example_9_8_4_corrected

-- 259:17-19 Enlarge the segment to recover every requested input and identify the cut root.
theorem p259_l18 (n : ℕ) (p : 0 < n) (R : ℝ) (q : 0 < R)
    (x : ℝ) (m : x ∈ Icc 0 R) :
    ∃ y ∈ Icc 0 (max 1 R), y^n = x ∧ y = Chapter05.RootOf x m.1 n p := by
  have t : 1 ≤ max (1:ℝ) R := le_max_left _ _
  have b : x ≤ max 1 R ^ n := by
    exact (m.2.trans (le_max_right 1 R)).trans (by simpa using pow_le_pow_right₀ t p)
  obtain ⟨y,⟨s,k⟩,_⟩ := RootByInversion n p _ (q.trans_le (le_max_right _ _)) x ⟨m.1,b⟩
  exact ⟨y,s,k,Chapter05.IdentifyRoot _ _ m.1 s.1 n p k⟩
abbrev EnlargedPowerSegment := p259_l18

end Tao.Analysis1.Chapter09
