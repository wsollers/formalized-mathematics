import Trench.IntroductionToRealAnalysis.Chapter02.ErrorBounds
import Trench.IntroductionToRealAnalysis.Chapter02.Multiplicity
import Trench.IntroductionToRealAnalysis.Chapter02.PowerLimits
import Trench.IntroductionToRealAnalysis.Chapter02.LocalRanges

/-! Supplementary hypotheses and distinctions needed when comparing answers. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology
variable {a b : ℝ} {f d : ℝ → ℝ}

-- @56:23-33 LeftEnvelopeIdentification
theorem p056_l23 (u : Bounds f (𝓝[<] a)) :
    Tendsto (fun x => sSup (f '' Ico x a)) (𝓝[<] a) (𝓝 (limsup f (𝓝[<] a))) ∧
    Tendsto (fun x => sInf (f '' Ico x a)) (𝓝[<] a) (𝓝 (liminf f (𝓝[<] a))) := by
  apply exercise_2_1_39 u (fun x => Ico x a)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
    exact mem_of_superset (Ioo_mem_nhdsLT hx) Ioo_subset_Ico_self
  · intro S h
    obtain ⟨y,p,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
    filter_upwards [Ioo_mem_nhdsLT p] with x hx
    exact fun _ h => k ⟨hx.1.trans_le h.1,h.2⟩

-- @56:23-33 InfiniteEnvelopeIdentification
theorem p056_l23_infinity (u : Bounds f atTop) :
    Tendsto (fun x => sSup (f '' Ici x)) atTop (𝓝 (limsup f atTop)) ∧
    Tendsto (fun x => sInf (f '' Ici x)) atTop (𝓝 (liminf f atTop)) := by
  apply exercise_2_1_39 u Ici (Eventually.of_forall Ici_mem_atTop)
  intro S h
  obtain ⟨y,p⟩ := mem_atTop_sets.mp h
  filter_upwards [eventually_ge_atTop y] with x hx using fun z hz => p z (hx.trans hz)

-- @57:14-19 RemovingTheFirstTailPointChangesTheBound
theorem p057_l14_counterexample :
    let u := fun t : ℝ => if t = 0 then (1:ℝ) else 0
    IsGreatest (u '' Ico 0 1) 1 ∧ IsGreatest (u '' Ioo 0 1) 0 := by
  intro u
  refine ⟨⟨⟨0,by norm_num,by simp [u]⟩,?_⟩,⟨⟨1/2,by norm_num,by norm_num [u]⟩,?_⟩⟩
  · rintro _ ⟨x,_,rfl⟩; unfold u; split <;> norm_num
  · rintro _ ⟨x,hx,rfl⟩; simp [u,hx.1.ne']

-- @57:14-19 ApproximationInsideHalfClosedTail
theorem p057_l14_corrected (h : a < b) (u : BddAbove (f '' Ico a b)) {ε : ℝ} (p : 0 < ε) :
    ∃ x ∈ Ico a b, sSup (f '' Ico a b) - ε < f x := by
  have q := (nonempty_Ico.mpr h).image f
  obtain ⟨_,⟨x,hx,rfl⟩,w⟩ := (lt_csSup_iff u q).mp (sub_lt_self _ p)
  exact ⟨x,hx,w⟩

-- @57:23-29 StrictExcessDoesNotSeparateTraces
theorem p057_l23_counterexample :
    UpperTrace (fun x => -x) (𝓝[<] (0:ℝ)) 0 ∧
    ∀ᶠ x in 𝓝[<] (0:ℝ), 0 < -x := by
  have p : ∀ᶠ x in 𝓝[<] (0:ℝ), 0 < -x :=
    eventually_mem_nhdsWithin.mono fun _ h => neg_pos.mpr h
  refine ⟨fun ε e => ⟨?_,(p.mono fun x hx => by linarith).frequently⟩,p⟩
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr e)] with x hx
  linarith [hx.1]

-- @62:30-33 ChangingTheCauchyEndpointFails
theorem p062_l30_counterexample :
    (∃ l, Tendsto (id : ℝ → ℝ) (𝓝[<] 1) (𝓝 l)) ∧
    limsup (id : ℝ → ℝ) (𝓝[<] 0) ≠ liminf (id : ℝ → ℝ) (𝓝[<] 1) := by
  have l : Tendsto (id : ℝ → ℝ) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have r : Tendsto (id : ℝ → ℝ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have w {F : Filter ℝ} {x : ℝ} (t : Tendsto id F (𝓝 x)) : Bounds id F :=
    ⟨⟨x-1,(t.eventually (lt_mem_nhds (by linarith : x-1 < x))).mono fun _ h => h.le⟩,
      ⟨x+1,(t.eventually (gt_mem_nhds (by linarith : x < x+1))).mono fun _ h => h.le⟩⟩
  exact ⟨⟨1,r⟩,by rw [((exercise_2_1_36_c (w l) _).mp l).2,
    ((exercise_2_1_36_c (w r) _).mp r).1]; norm_num⟩

-- @62:28-34 CauchyTailsShareOneTrace
theorem p062_l30_corrected (h : ∀ ε : ℝ, 0 < ε →
    ∃ S ∈ 𝓝[<] a, ∀ x ∈ S, ∀ y ∈ S, |f x-f y| < ε) :
    Bounds f (𝓝[<] a) ∧ limsup f (𝓝[<] a) = liminf f (𝓝[<] a) := by
  obtain ⟨l,t⟩ := exercise_2_1_38.mpr h
  exact ⟨⟨⟨l-1,(t.eventually (lt_mem_nhds (by linarith : l-1 < l))).mono fun _ e => e.le⟩,
    ⟨l+1,(t.eventually (gt_mem_nhds (by linarith : l < l+1))).mono fun _ e => e.le⟩⟩,
    t.limsup_eq.trans t.liminf_eq.symm⟩

-- @62:35-38 RightEnvelopeIdentification
theorem p062_l35 (u : Bounds f (𝓝[>] a)) :
    Tendsto (fun x => sSup (f '' Ioc a x)) (𝓝[>] a) (𝓝 (limsup f (𝓝[>] a))) ∧
    Tendsto (fun x => sInf (f '' Ioc a x)) (𝓝[>] a) (𝓝 (liminf f (𝓝[>] a))) := by
  apply exercise_2_1_39 u (Ioc a)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    exact mem_of_superset (Ioo_mem_nhdsGT hx) Ioo_subset_Ioc_self
  · intro S h
    obtain ⟨y,p,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    filter_upwards [Ioo_mem_nhdsGT p] with x hx
    exact fun _ h => k ⟨h.1,h.2.trans_lt hx.2⟩

-- @51:6-23 UnboundedOscillationOnBothSides
theorem p051_l06 (δ : ℝ) (h : 0 < δ) (M : ℝ) :
    let q := fun x : ℝ => (1/x^2)*sin (1/x)
    ∃ x ∈ Ioo 0 δ, ∃ y ∈ Ioo 0 δ,
      M < q x ∧ q y < -M ∧ q (-x) < -M ∧ M < q (-y) := by
  intro q
  have pick (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) :
      ∃ x ∈ Ioo 0 δ, M < 1/x^2 ∧ sin (1/x) = w := by
    have p := example_2_1_12.2.2.1.mono_left
      (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ e => ne_of_gt e))
    obtain ⟨x,⟨u,v⟩,e⟩ := example_2_1_6.2.2 w hw _ (inter_mem
      (Ioo_mem_nhdsGT h) (p.eventually (eventually_gt_atTop M)))
    exact ⟨x,u,v,e⟩
  obtain ⟨x,hx,p,r⟩ := pick 1 (by norm_num)
  obtain ⟨y,hy,s,t⟩ := pick (-1) (by norm_num)
  simp only [one_div] at r t
  exact ⟨x,hx,y,hy,by simpa [q,r] using p,by simpa [q,t] using s,
    by simpa [q,r,div_neg] using p,by simpa [q,t,div_neg] using s⟩

-- @75:47-50 PositiveIntervalWithoutLeastElement
theorem p075_l47 : ¬ ∃ x, IsLeast (Ioo (0:ℝ) 1) x := by
  rintro ⟨x,h,m⟩
  have p := h.1
  exact (not_lt.mpr (m (show x/2 ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [h.2])))
    (by linarith)

theorem compactTraces (m : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b))
    {c : ℝ} (h : c ∈ Icc a b) :
    ContinuousWithinAt f (Icc a b) c ∨ p065_l39 f a b c := by
  by_cases q : ContinuousWithinAt f (Icc a b) c
  · exact Or.inl q
  have w := h.1.trans h.2
  let r := fun x => min b (max a x)
  have v (x) : r x ∈ Icc a b := ⟨le_min w (le_max_left ..),min_le_left ..⟩
  have e (x) (hx : x ∈ Icc a b) : r x = x := by simp [r,max_eq_right hx.1,min_eq_right hx.2]
  have s : Monotone r := fun _ _ t => min_le_min le_rfl (max_le_max le_rfl t)
  have k : MonotoneOn (f ∘ r) univ ∨ AntitoneOn (f ∘ r) univ :=
    m.imp (fun l _ _ _ _ t => l (v _) (v _) (s t)) (fun l _ _ _ _ t => l (v _) (v _) (s t))
  obtain ⟨l,u,t,z,_⟩ := theorem_2_1_9_c (c := c) univ_mem k
  refine Or.inr ⟨h,fun p => ⟨l,t.congr' ?_⟩,fun p => ⟨u,z.congr' ?_⟩,q⟩
  · filter_upwards [Ioo_mem_nhdsLT p] with x hx using congrArg f (e x ⟨hx.1.le,hx.2.le.trans h.2⟩)
  · filter_upwards [Ioo_mem_nhdsGT p] with x hx using congrArg f (e x ⟨h.1.trans hx.1.le,hx.2.le⟩)

-- @76:6-8 OnlyJumpsForMonotoneMaps
theorem p076_l06 {I : Set ℝ} (o : I.OrdConnected)
    (m : MonotoneOn f I ∨ AntitoneOn f I) {c : ℝ} (h : c ∈ I) :
    ContinuousWithinAt f I c ∨
      (¬ ContinuousWithinAt f I c ∧
       ((∃ x ∈ I, x < c) → ∃ l, Tendsto f (𝓝[<] c) (𝓝 l)) ∧
       ((∃ x ∈ I, c < x) → ∃ r, Tendsto f (𝓝[>] c) (𝓝 r))) := by
  by_cases k : ContinuousWithinAt f I c
  · exact Or.inl k
  refine Or.inr ⟨k,?_,?_⟩
  · rintro ⟨x,hx,p⟩
    have s := o.out hx h
    rcases compactTraces (m.imp (fun v => v.mono s) (fun v => v.mono s))
      (right_mem_Icc.mpr p.le) with t|t
    · exact ⟨_,t.tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT p) Ioo_subset_Icc_self))⟩
    · exact t.2.1 p
  · rintro ⟨x,hx,p⟩
    have s := o.out h hx
    rcases compactTraces (m.imp (fun v => v.mono s) (fun v => v.mono s))
      (left_mem_Icc.mpr p.le) with t|t
    · exact ⟨_,t.tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT p) Ioo_subset_Icc_self))⟩
    · exact t.2.2.1 p

-- @76:14-21 ClosedTraceBoundsForMonotoneImages
theorem p076_l14_corrected {l r : ℝ} (m : MonotoneOn f (Ioo a b))
    (u : Tendsto f (𝓝[>] a) (𝓝 l)) (v : Tendsto f (𝓝[<] b) (𝓝 r)) :
    f '' Ioo a b ⊆ Icc l r := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨le_of_tendsto u ?_,ge_of_tendsto v ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact m ⟨hy.1,hy.2.trans hx.2⟩ hx hy.2.le
  · filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact m hx ⟨hx.1.trans hy.1,hy.2⟩ hy.1.le

-- @82:10-11 PositiveExponentialCharacter
theorem p082_l10 (h : 0 < a) : StrictMono (fun x => exp (a*x)) ∧
    Tendsto (fun x => exp (a*x)) atTop atTop ∧ Tendsto (fun x => exp (a*x)) atBot (𝓝 0) :=
  exercise_2_2_33_d (f := fun x => exp (a*x)) (exercise_2_2_12_a a) (exercise_2_2_12_b a)
    (one_lt_exp_iff.mpr (by simpa using h))

-- @82:40-41 DifferentiabilityOnOpenSets
def p082_l40_open (S : Set ℝ) (f : ℝ → ℝ) :=
  IsOpen S ∧ ∀ x ∈ S, DifferentiableAt ℝ f x

-- @82:40-42 ContinuousDifferentiabilityOnOpenSets
def p082_l40_continuous (S : Set ℝ) (f : ℝ → ℝ) :=
  p082_l40_open S f ∧ ContinuousOn (deriv f) S

theorem principalSineBand (x : ℝ) :
    ∃ k : ℤ, 0 ≤ x-k*(2*π) ∧ x-k*(2*π) < 2*π := by
  let k := ⌊x/(2*π)⌋
  have p : 0 < 2*π := by positivity
  have l : (k:ℝ) ≤ x/(2*π) := Int.floor_le _
  have r : x/(2*π) < (k:ℝ)+1 := Int.lt_floor_add_one _
  exact ⟨k,sub_nonneg.mpr ((le_div_iff₀ p).mp l),by linarith [(div_lt_iff₀ p).mp r]⟩

-- @562:4-6 OpenSineBands
theorem answer_2_2_21_b (x : ℝ) :
    0 < sin x ↔ ∃ k : ℤ, x ∈ Ioo (k*(2*π)) (k*(2*π)+π) := by
  constructor
  · intro h
    obtain ⟨k,l,r⟩ := principalSineBand x
    rw [← sin_sub_int_mul_two_pi x k] at h
    refine ⟨k,sub_pos.mp (l.lt_of_ne fun e => by rw [← e,sin_zero] at h; exact h.false),?_⟩
    by_contra! q
    have t := sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith : x-k*(2*π)-2*π ≤ 0) (by linarith)
    rw [sin_sub_two_pi] at t
    exact h.not_ge t
  · rintro ⟨k,l,r⟩
    rw [← sin_sub_int_mul_two_pi x k]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

-- @562:6-7 BetweenSuccessiveMultiplesOfPi
theorem answer_2_2_21_c (x : ℝ) :
    (∀ j : ℤ, x ≠ j*π) ↔ ∃ k : ℤ, x ∈ Ioo (k*π) ((k+1:ℤ)*π) := by
  constructor
  · intro h
    let k := ⌊x/π⌋
    have l : (k:ℝ) ≤ x/π := Int.floor_le _
    have r : x/π < (k:ℝ)+1 := Int.lt_floor_add_one _
    refine ⟨k,lt_of_le_of_ne ((le_div_iff₀ pi_pos).mp l) (h k).symm,?_⟩
    simpa using (div_lt_iff₀ pi_pos).mp r
  · rintro ⟨k,l,r⟩ j rfl
    have v : k < j := by exact_mod_cast (lt_of_mul_lt_mul_right l pi_pos.le)
    have w : j < k+1 := by exact_mod_cast (lt_of_mul_lt_mul_right r pi_pos.le)
    omega

-- @562:7-10 ClosedDoubleAngleBands
theorem answer_2_2_21_d (x : ℝ) :
    0 ≤ sin (2*x) ↔ ∃ k : ℤ, x ∈ Icc (k*π) (k*π+π/2) := by
  constructor
  · intro h
    obtain ⟨k,l,r⟩ := principalSineBand (2*x)
    rw [← sin_sub_int_mul_two_pi (2*x) k] at h
    refine ⟨k,by linarith,?_⟩
    by_contra! q
    have t := sin_neg_of_neg_of_neg_pi_lt
      (by linarith : 2*x-k*(2*π)-2*π < 0) (by linarith)
    rw [sin_sub_two_pi] at t
    exact h.not_gt t
  · rintro ⟨k,l,r⟩
    rw [← sin_sub_int_mul_two_pi (2*x) k]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

-- @80:47-66 ContinuitySetOnTheNaturalDomain
theorem p080_l47 {D : Set ℝ} (h : ContinuousOn f D) :
    {x | definition_2_2_1_a D f x} = interior D := by
  ext x
  rw [mem_setOf_eq,definition_2_2_1_a,mem_interior_iff_mem_nhds]
  exact ⟨And.left,fun m => ⟨m,(h x (mem_of_mem_nhds m)).continuousAt m⟩⟩

-- @80:53-53 ExactLogSineExclusions
theorem p080_l53 (x : ℝ) :
    0 < 1 + sin x ↔ ∀ k : ℤ, x ≠ -(π/2)+k*(2*π) := by
  have t : 0 < 1 + sin x ↔ sin x ≠ -1 := by
    constructor
    · intro h e; linarith
    · intro h; linarith [(neg_one_le_sin x).lt_of_ne h.symm]
  rw [t,Ne,sin_eq_neg_one_iff,not_exists]
  exact forall_congr' fun _ => not_congr eq_comm

-- @80:58-63 CommonSecantExclusions
theorem p080_l58 (x : ℝ) :
    (0 < 1-sin x^2 ↔ cos x ≠ 0) ∧ (cos x ≠ 0 ↔ ∀ k : ℤ, x ≠ (2*k+1)*π/2) := by
  refine ⟨?_,exercise_2_1_3_a x⟩
  rw [show 1-sin x^2 = cos x^2 by linarith [sin_sq_add_cos_sq x]]
  exact sq_pos_iff

-- @562:13-14 SpuriousLogSineExclusion
theorem answer_2_2_23_c_counterexample :
    ∃ k : ℤ, let x := 2*(k:ℝ)+3*π/2
             0 < 1+sin x ∧ ContinuousAt (fun t => log (1+sin t)) x := by
  refine ⟨1,?_⟩
  have s : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
  have p : sin (2*((1:ℤ):ℝ)+3*π/2) ≠ -1 := by
    rw [show 2*((1:ℤ):ℝ)+3*π/2 = (1+1)+π+π/2 by push_cast; ring,
      sin_add_pi_div_two,cos_add_pi,cos_add]
    nlinarith [sin_sq_add_cos_sq 1,sq_pos_of_ne_zero s.ne']
  exact ⟨(exercise_2_2_23_c p).2,(exercise_2_2_23_c p).1⟩

-- @562:19-23 SpuriousSecantExclusion
theorem answer_2_2_23_f_counterexample :
    ∃ k : ℤ, let x := (k:ℝ)+π/2
             cos x ≠ 0 ∧ ContinuousAt (fun y => sin (1/cos y)) x ∧
               ContinuousAt (fun y => 1/√(1-sin y^2)) x := by
  have s : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
  have p : cos (((1:ℤ):ℝ)+π/2) ≠ 0 := by simp [cos_add,s.ne']
  exact ⟨1,p,exercise_2_2_23_f p,exercise_2_2_23_g p⟩

-- @97:4-10 ExtendedDerivative
def p097_l04 (f : ℝ → ℝ) (c : ℝ) := p052_l03 (slope f c) (𝓝[≠] c)

-- @98:36-51 VanishingDiagonalDenominator
theorem p098_l36_counterexample :
    (∀ x : ℝ, HasDerivAt id 1 x) ∧ (1:ℝ) ≠ 0 ∧
      ∃ x ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, id x - id t = 0 :=
  ⟨hasDerivAt_id,one_ne_zero,1/2,by norm_num,1/2,by norm_num,sub_self _⟩

-- @98:36-51 SecantRatioAtDistinctArguments
theorem p098_l36_corrected {g e : ℝ → ℝ} {I : Set ℝ} (o : I.OrdConnected)
    (df : ∀ x ∈ I, HasDerivAt f (d x) x) (dg : ∀ x ∈ I, HasDerivAt g (e x) x)
    (n : ∀ x ∈ I, e x ≠ 0) (ha : a ∈ I) (hb : b ∈ I) (h : a < b) :
    g b ≠ g a ∧ ∃ c ∈ Ioo a b, (f b-f a)/(g b-g a) = d c/e c := by
  have sub := o.out ha hb
  have v (x : ℝ) (hx : x ∈ Ioo a b) : x ∈ I := sub (Ioo_subset_Icc_self hx)
  have u : ContinuousOn g (Icc a b) := fun x hx => (dg x (sub hx)).continuousAt.continuousWithinAt
  have ne : g b ≠ g a := by
    intro he
    obtain ⟨c,hc,hz⟩ := bothRolle (v := e) h.ne
      (by rwa [uIcc_of_le h.le]) (by rw [uIoo_of_lt h]; exact fun x hx => dg x (v x hx)) he.symm
    rw [uIoo_of_lt h] at hc
    exact n c (v c hc) hz
  obtain ⟨c,hc,t⟩ := theorem_2_3_10 (f := f) (g := g) (F := d) (G := e) h
    (fun x hx => (df x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx => df x (v x hx)) u (fun x hx => dg x (v x hx))
  exact ⟨ne,c,hc,(div_eq_div_iff (sub_ne_zero.mpr ne) (n c (v c hc))).mpr t⟩

-- @98:40-41 AtMostOneDenominatorZero
theorem p098_l40 {g e : ℝ → ℝ} {I : Set ℝ} (o : I.OrdConnected)
    (dg : ∀ x ∈ I, HasDerivAt g (e x) x) (n : ∀ x ∈ I, e x ≠ 0) :
    Set.InjOn g I := by
  intro x hx y hy he
  rcases lt_trichotomy x y with p|p|p
  · exact False.elim ((p098_l36_corrected o dg dg n hx hy p).1 he.symm)
  · exact p
  · exact False.elim ((p098_l36_corrected o dg dg n hy hx p).1 he)

-- @99:22-30 EscapingPairAnchorFactor
theorem p099_l22 {g : ℝ → ℝ} {F : Filter ℝ} (h : p100_l13 f g F) (x : ℝ) :
    Tendsto (fun y => (1-g x/g y)/(1-f x/f y)) F (𝓝 1) := by
  have vanish {u : ℝ → ℝ} (v : EscapeToEnd u F) :
      Tendsto (fun y => 1-u x/u y) F (𝓝 1) := by
    have t : Tendsto (fun y => (u y)⁻¹) F (𝓝 0) :=
      v.elim (fun w => tendsto_inv_atTop_zero.comp w) (fun w => tendsto_inv_atBot_zero.comp w)
    simpa [div_eq_mul_inv] using (t.const_mul (u x)).const_sub 1
  simpa using! (vanish h.2).div (vanish h.1) one_ne_zero

-- @562:57-57 ReciprocalDominanceExcludesNegativeEscape
theorem answer_2_4_12_counterexample :
    ¬ Tendsto (fun x => 1/x+log (tan x)) (𝓝[>] 0) atBot := by
  intro h
  obtain ⟨x,p,q⟩ := ((exercise_2_4_12.eventually (eventually_gt_atTop 0)).and
    (h.eventually (eventually_lt_atBot 0))).exists
  exact p.asymm q

-- @106:68-68 ThresholdRecursionStartsAfterOne
theorem p106_l68_counterexample :
    ¬ ∃ u : ℕ → ℝ, u 1 = 0 ∧ ∀ n ≥ 1, u n = exp (u (n-1)) := by
  rintro ⟨u,p,q⟩
  exact (exp_pos _).ne' ((q 1 le_rfl).symm.trans p)

-- @106:68-68 ShiftedThresholdRecursion
theorem p106_l68_corrected : (exp^[0]) 0 = 0 ∧
    ∀ n : ℕ, (exp^[n+1]) 0 = exp ((exp^[n]) 0) :=
  ⟨rfl,fun n => Function.iterate_succ_apply' exp n 0⟩

-- @112:41-44 LocalContactCannotControlAFixedError
theorem p112_l41 (n : ℕ) (h : a ≠ b) (B : ℝ) :
    ∃ g : ℝ → ℝ, p082_l40 (n+1) g a ∧
      Tendsto (fun x => (g x-p108_l19 g (n+1) a x)/(x-a)^(n+1)) (𝓝[≠] a) (𝓝 0) ∧
      g b-p108_l19 g (n+1) a b = B := by
  let g := fun x : ℝ => if x = b then B else 0
  have e {x : ℝ} (p : x ≠ b) : g =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
    eventuallyEq_of_mem (isOpen_ne.mem_nhds p) fun _ q => if_neg q
  have z (k : ℕ) {x : ℝ} (p : x ≠ b) : iteratedDeriv k g x = 0 :=
    ((e p).iteratedDeriv_eq k).trans iteratedDeriv_const_zero
  have d : p082_l40 (n+1) g a :=
    orderCongr (e h) (pointOfTower fun k _ => by
      rw [show iteratedDeriv k (0 : ℝ → ℝ) = fun _ => 0 from funext fun _ => iteratedDeriv_const_zero]
      exact differentiable_const _)
  refine ⟨g,d,theorem_2_5_1 d,?_⟩
  rw [(p108_l27 ..).1]
  have t (k : ℕ) : jet g a k = 0 := by simp [jet,z k h]
  simp [p107_l35,t,show g b = B by simp [g]]

-- @113:3-11 NoStrictIntermediatePointAtTheCenter
theorem p113_l03_counterexample :
    (∀ x : ℝ, p082_l40 1 exp x) ∧ ¬ ∃ z ∈ uIoo (0:ℝ) 0,
      exp 0-p108_l19 exp 0 0 0 = deriv exp z * (0-0) :=
  ⟨expPoint 1,by simp⟩

-- @113:3-11 RemainderAtTheCenter
theorem p113_l03 (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    f a - p108_l19 f n a a = iteratedDeriv (n+1) f a / ((n+1).factorial:ℝ)*(a-a)^(n+1) := by
  simp [p108_l19]

-- @114:18-23 WrongDerivativeOrderInFirstStencil
theorem p114_l18_counterexample :
    let f := fun x : ℝ => x
    (∀ x : ℝ, p082_l40 2 f x) ∧ ∀ c ∈ Ioo (0:ℝ) 1,
      (f 1-f 0)/1-deriv f 0 ≠ deriv f c*1/2 := by
  intro f
  have t : deriv f = fun _ => 1 := funext fun x => (hasDerivAt_id' x).deriv
  refine ⟨fun x => ⟨Eventually.of_forall fun y => ⟨Eventually.of_forall fun _ => trivial,
    by simpa [f] using (hasDerivAt_id' y).differentiableAt⟩,?_⟩,fun c _ => ?_⟩
  · rw [iteratedDeriv_one,t]; exact differentiableAt_const _
  · rw [t]; norm_num [f]

-- @114:18-29 ExactForwardSlopeError
theorem p114_l18_corrected (h : 0 < b) (v : OnStep 2 f a b) :
    ∃ z ∈ Ioo a (a+b), (f (a+b)-f a)/b-deriv f a = iteratedDeriv 2 f z*b/2 := by
  obtain ⟨z,m,e⟩ := secondOrder h.ne' v
  rw [uIoo_of_lt (by linarith)] at m
  exact ⟨z,m,by rw [e]; field_simp; ring⟩

-- @115:7-12 OpenIntervalContinuityAloneIsInsufficient
theorem p115_l07_counterexample :
    let u := fun x : ℝ => if x = 1 then (1:ℝ) else 0
    ContinuousOn u (Ioo 0 1) ∧ (∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt u 0 y) ∧
      ¬ ∃ y ∈ Ioo (0:ℝ) 1, u 1-u 0 = deriv u y * (1-0) := by
  intro u
  have d (y) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt u 0 y :=
    (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Iio_mem_nhds hy.2) fun _ e => if_neg (ne_of_lt e))
  refine ⟨fun y hy => (d y hy).continuousAt.continuousWithinAt,d,?_⟩
  rintro ⟨y,hy,q⟩
  rw [(d y hy).deriv] at q
  norm_num [u] at q

-- @562:86-87 ShiftRightOfContinuousDerivative
theorem answer_2_4_41_b (u : ∀ᶠ x in 𝓝 a, HasDerivAt f (d x) x) (v : ContinuousAt d a) :
    let g := fun x => if x ≤ a then f x else 1+f x
    Tendsto (deriv g) (𝓝[≠] a) (𝓝 (d a)) ∧ ¬ ContinuousAt g a ∧ ¬ DifferentiableAt ℝ g a := by
  intro g
  have p : ¬ ContinuousAt g a := by
    intro c
    have t := u.self_of_nhds.continuousAt
    have l : Tendsto g (𝓝[>] a) (𝓝 (1+f a)) :=
      ((t.tendsto.mono_left nhdsWithin_le_nhds).const_add 1).congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun _ h => (if_neg (not_le.mpr h)).symm)
    have q := tendsto_nhds_unique (c.tendsto.mono_left nhdsWithin_le_nhds) l
    simp [g] at q
  refine ⟨(continuousAt_iff_punctured_nhds.mp v).congr' ?_,p,fun r => p r.continuousAt⟩
  filter_upwards [u.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx (e : x ≠ a)
  rcases e.lt_or_gt with h|h
  · exact (hx.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Iio_mem_nhds h) fun _ m => if_pos (le_of_lt m))).deriv.symm
  · exact ((hx.const_add 1).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds h) fun _ m => if_neg (not_le.mpr m))).deriv.symm

theorem nonzeroNearLimit (t : Tendsto f (𝓝[≠] a) (𝓝 b))
    (h : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (d x) x ∧ d x ≠ 0) :
    ∀ᶠ x in 𝓝[≠] a, f x ≠ b := by
  let g := fun x => if x = a then b else f x
  have c : ContinuousAt g a := by
    apply continuousAt_iff_punctured_nhds.mpr
    rw [show g a = b by simp [g]]
    exact t.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ e => (if_neg e).symm)
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ,p,m⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds a p)] with x (hx : x ≠ a) k
  have s : uIcc a x ⊆ Metric.ball a δ := by
    rw [Real.ball_eq_Ioo] at k ⊢
    exact ordConnected_Ioo.uIcc_subset (by constructor <;> linarith) k
  have u (y : ℝ) (hy : y ∈ uIcc a x) (q : y ≠ a) : HasDerivAt g (d y) y :=
    ((m (s hy) q).1).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ne.mem_nhds q) fun _ e => if_neg e)
  intro e
  have v : ContinuousOn g (uIcc a x) := by
    intro y hy
    by_cases q : y = a
    · subst y; exact c.continuousWithinAt
    exact (u y hy q).continuousAt.continuousWithinAt
  obtain ⟨y,hy,w⟩ := bothRolle (v := d) hx.symm v (fun y hy => u y (uIoo_subset_uIcc_self hy)
    (by rintro rfl; exact left_notMem_uIoo hy)) (by simp [g,hx,e])
  exact (m (s (uIoo_subset_uIcc_self hy)) (by rintro rfl; exact left_notMem_uIoo hy)).2 w

-- @107:3-9 PuncturedSlopesAvoidLimitingValue
theorem p107_l03 (t : Tendsto f (𝓝[≠] a) (𝓝 0))
    (h : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (d x) x ∧ d x ≠ 0) :
    Tendsto (fun x => |f x| ^ f x) (𝓝[≠] a) (𝓝 1) :=
  exercise_2_4_44_a t (nonzeroNearLimit t h)

-- @107:10-13 ExponentDenominatorEventuallyNonzero
theorem p107_l10 (t : Tendsto f (𝓝[≠] a) (𝓝 1))
    (h : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (d x) x ∧ d x ≠ 0) :
    ∀ᶠ x in 𝓝[≠] a, 0 < |f x| ∧ f x - 1 ≠ 0 := by
  filter_upwards [t.eventually (lt_mem_nhds zero_lt_one),nonzeroNearLimit t h] with x p q
  exact ⟨abs_pos.mpr (ne_of_gt p),sub_ne_zero.mpr q⟩

-- @118:3-25 ZerothOrderContactCanIgnoreTheValue
theorem p118_l03_counterexample :
    let u := fun x : ℝ => if x = 0 then (1:ℝ) else 0
    p082_l40 0 u 0 ∧ p082_l40 0 (fun _ => 0) 0 ∧
      Tendsto (fun x => (u x - p107_l35 (fun _ => 0) 0 0 x)/(x-0)^0)
        (𝓝[≠] 0) (𝓝 0) ∧ jet u 0 0 ≠ 0 ∧ iteratedDeriv 0 u 0 ≠ 0 := by
  intro u
  refine ⟨trivial,trivial,tendsto_const_nhds.congr' ?_,by simp [jet,u],by simp [u]⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  simp [u,hx,p107_l35]

-- @118:42-69 MissingSecondOrderWeight
theorem p118_l42_counterexample :
    let g := fun x : ℝ => x^2
    let f := fun x : ℝ => x
    p082_l40 2 g 0 ∧ p082_l40 2 f (g 0) ∧
    iteratedDeriv 2 (f ∘ g) 0 ≠ deriv f (g 0)*(iteratedDeriv 2 g 0/2) +
      iteratedDeriv 2 f (g 0)*(deriv g 0)^2 := by
  intro g f
  have t : deriv g = fun y => 2*y := funext fun x => by simp [g]
  have u : deriv f = fun _ => 1 := funext fun x => (hasDerivAt_id' x).deriv
  refine ⟨⟨Eventually.of_forall fun y => ⟨Eventually.of_forall fun _ => trivial,
    by simpa [g] using (hasDerivAt_pow 2 y).differentiableAt⟩,?_⟩,
    ⟨Eventually.of_forall fun y => ⟨Eventually.of_forall fun _ => trivial,
    by simpa [f] using (hasDerivAt_id' y).differentiableAt⟩,?_⟩,?_⟩
  · rw [iteratedDeriv_one,t]; fun_prop
  · rw [iteratedDeriv_one,u]; fun_prop
  have r : iteratedDeriv 2 g 0 = 2 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,t]
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).deriv
  rw [show f ∘ g = g from rfl,r,t,u]
  norm_num [g]

-- @118:42-69 SecondOrderChainWithBothTerms
theorem p118_l42_corrected {g : ℝ → ℝ} (u : p082_l40 2 f (g a)) (v : p082_l40 2 g a) :
    iteratedDeriv 2 (f ∘ g) a =
      deriv f (g a)*iteratedDeriv 2 g a + iteratedDeriv 2 f (g a)*(deriv g a)^2 := by
  have t := (pointFirst v).hasDerivAt
  have e : deriv (f ∘ g) =ᶠ[𝓝 a] fun x => deriv f (g x)*deriv g x := by
    filter_upwards [v.1,t.continuousAt.tendsto.eventually u.1] with x hx h
    exact ((pointFirst h).hasDerivAt.comp x (pointFirst hx).hasDerivAt).deriv
  have m : DifferentiableAt ℝ (deriv f) (g a) := by simpa using u.2
  have n : DifferentiableAt ℝ (deriv g) a := by simpa using v.2
  have w := ((m.hasDerivAt.comp a t).fun_mul n.hasDerivAt).congr_of_eventuallyEq e
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [w.deriv,Function.comp_apply]
  ring

-- @121:13-13 DifferencesAgreeWithDerivativesAtLowDegree
theorem p121_l13 (m n : ℕ) (u : m ≤ n) (x a h : ℝ) (p : 0 < h) :
    p120_l59 h n (fun t => (t-a)^m) x / h^n =
      iteratedDeriv n (fun t => (t-a)^m) x := by
  rw [exercise_2_5_19_corrected x a p m n u,
    iteratedDeriv_comp_sub_const n (fun z : ℝ => z^m) a]; dsimp only; rw [iteratedDeriv_pow]
  rcases u.eq_or_lt with rfl|v
  · simp [Nat.descFactorial_self,p.ne']
  · simp [v.ne,Nat.descFactorial_eq_zero_iff_lt.mpr v]

-- @121:30-35 EmptyBoundIndex
theorem exercise_2_5_21_counterexample (a : ℝ) (f : ℝ → ℝ) :
    ¬ ∃ M, IsLUB ((fun y => |iteratedDeriv 3 f y|) '' Ioo a a) M := by
  rintro ⟨M,_,m⟩
  have v : M ≤ M-1 := m (by simp [upperBounds])
  linarith

-- @121:36-48 ForwardErrorWithActualSupremum
theorem p121_l36 {n : ℕ} (q : 0 < n) (p : 0 < b)
    (d : ∀ y ∈ Icc a (a+n*b), p082_l40 (n+1) f y)
    (k : BddAbove ((fun y => |iteratedDeriv (n+1) f y|) '' Ioo a (a+n*b))) :
    ∃ M, IsLUB ((fun y => |iteratedDeriv (n+1) f y|) '' Ioo a (a+n*b)) M ∧
      |p120_l59 b n f a/b^n-iteratedDeriv n f a| ≤ n*M*b := by
  have u : a < a+n*b := lt_add_of_pos_right a (by positivity)
  exact ⟨_,isLUB_csSup ((nonempty_Ioo.mpr u).image _) k,
    exercise_2_5_22 n p d (fun _ h => le_csSup k (mem_image_of_mem _ h))⟩

-- @121:36-48 NoRealSupremumForZeroStepCount
theorem p121_l36_counterexample (a : ℝ) (f : ℝ → ℝ) :
    ¬ ∃ M, IsLUB ((fun y => |deriv f y|) '' Ioo a a) M := by
  rintro ⟨M,_,m⟩
  have v : M ≤ M-1 := m (by simp [upperBounds])
  linarith

-- @121:49-55 RepeatedNodeDoesNotEnforceTangency
theorem exercise_2_5_23_counterexample :
    let f := fun x : ℝ => x
    let p := fun _ : ℝ => (0:ℝ)
    (∀ y : ℝ, p082_l40 2 f y) ∧ (∀ i : Fin 2, p (0*i.val) = f (0*i.val)) ∧
    ¬ ∃ z ∈ Ioo (-2:ℝ) 2, f 1 = p 1 + iteratedDeriv 2 f z / 2 * (1-0)*(1-0) := by
  intro f p
  have t : deriv f = fun _ => 1 := funext fun y => (hasDerivAt_id' y).deriv
  refine ⟨fun y => ⟨Eventually.of_forall fun z =>
      ⟨Eventually.of_forall fun _ => trivial,by simpa [f] using (hasDerivAt_id' z).differentiableAt⟩,
      by rw [iteratedDeriv_one,t]; exact differentiableAt_const _⟩,by simp [p,f],?_⟩
  rintro ⟨z,_,e⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one,t] at e
  norm_num [f,p] at e

abbrev LeftEnvelopeIdentification := @p056_l23
abbrev InfiniteEnvelopeIdentification := @p056_l23_infinity
abbrev RemovingTheFirstTailPointChangesTheBound := @p057_l14_counterexample
abbrev ApproximationInsideHalfClosedTail := @p057_l14_corrected
abbrev StrictExcessDoesNotSeparateTraces := @p057_l23_counterexample
abbrev ChangingTheCauchyEndpointFails := @p062_l30_counterexample
abbrev CauchyTailsShareOneTrace := @p062_l30_corrected
abbrev RightEnvelopeIdentification := @p062_l35
abbrev UnboundedOscillationOnBothSides := @p051_l06
abbrev PositiveIntervalWithoutLeastElement := @p075_l47
abbrev OnlyJumpsForMonotoneMaps := @p076_l06
abbrev ClosedTraceBoundsForMonotoneImages := @p076_l14_corrected
abbrev PositiveExponentialCharacter := @p082_l10
abbrev DifferentiabilityOnOpenSets := @p082_l40_open
abbrev ContinuousDifferentiabilityOnOpenSets := @p082_l40_continuous
abbrev OpenSineBands := @answer_2_2_21_b
abbrev BetweenSuccessiveMultiplesOfPi := @answer_2_2_21_c
abbrev ClosedDoubleAngleBands := @answer_2_2_21_d
abbrev ContinuitySetOnTheNaturalDomain := @p080_l47
abbrev ExactLogSineExclusions := @p080_l53
abbrev CommonSecantExclusions := @p080_l58
abbrev SpuriousLogSineExclusion := @answer_2_2_23_c_counterexample
abbrev SpuriousSecantExclusion := @answer_2_2_23_f_counterexample
abbrev ExtendedDerivative := @p097_l04
abbrev VanishingDiagonalDenominator := @p098_l36_counterexample
abbrev SecantRatioAtDistinctArguments := @p098_l36_corrected
abbrev AtMostOneDenominatorZero := @p098_l40
abbrev EscapingPairAnchorFactor := @p099_l22
abbrev ReciprocalDominanceExcludesNegativeEscape := @answer_2_4_12_counterexample
abbrev ThresholdRecursionStartsAfterOne := @p106_l68_counterexample
abbrev ShiftedThresholdRecursion := @p106_l68_corrected
abbrev LocalContactCannotControlAFixedError := @p112_l41
abbrev NoStrictIntermediatePointAtTheCenter := @p113_l03_counterexample
abbrev RemainderAtTheCenter := @p113_l03
abbrev WrongDerivativeOrderInFirstStencil := @p114_l18_counterexample
abbrev ExactForwardSlopeError := @p114_l18_corrected
abbrev OpenIntervalContinuityAloneIsInsufficient := @p115_l07_counterexample
abbrev ShiftRightOfContinuousDerivative := @answer_2_4_41_b
abbrev PuncturedSlopesAvoidLimitingValue := @p107_l03
abbrev ExponentDenominatorEventuallyNonzero := @p107_l10
abbrev ZerothOrderContactCanIgnoreTheValue := @p118_l03_counterexample
abbrev MissingSecondOrderWeight := @p118_l42_counterexample
abbrev SecondOrderChainWithBothTerms := @p118_l42_corrected
abbrev DifferencesAgreeWithDerivativesAtLowDegree := @p121_l13
abbrev EmptyBoundIndex := @exercise_2_5_21_counterexample
abbrev ForwardErrorWithActualSupremum := @p121_l36
abbrev NoRealSupremumForZeroStepCount := @p121_l36_counterexample
abbrev RepeatedNodeDoesNotEnforceTangency := @exercise_2_5_23_counterexample

end
end Trench.IntroductionToRealAnalysis.Chapter02
