import Zorich.MathematicalAnalysis1.Chapter06.Dirichlet
import Zorich.MathematicalAnalysis1.Chapter06.Semicircle

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b c x y I J p : ℝ} {ω α : EndPoint} {f : ℝ → ℝ}

def EndPoint.above : EndPoint → Set ℝ
  | .finite A => Ioi A
  | .infinity => univ
def EndPoint.fromRight : EndPoint → Filter ℝ
  | .finite A => 𝓝[>] A
  | .infinity => atBot
instance (α : EndPoint) : NeBot α.fromRight := by cases α <;> unfold EndPoint.fromRight <;> infer_instance
def LeftTail (f : ℝ → ℝ) (α : EndPoint) (b I : ℝ) : Prop :=
  match α with
  | .finite A => p414_l58 f A b I
  | .infinity => p414_l68 f b I

lemma earlier (h : x ∈ α.above) : ∀ᶠ t in α.fromRight, t < x ∧ t ∈ α.above := by
  cases α with
  | infinity => exact (eventually_lt_atBot x).mono fun _ ht => ⟨ht,trivial⟩
  | finite A => exact (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show A < x from h))).and self_mem_nhdsWithin

lemma LeftTail.data (h : LeftTail f α b I) :
    b ∈ α.above ∧ (∀ t ∈ α.above, t < b → Proper f t b) ∧
      Tendsto (fun t => ∫ x in t..b, f x) α.fromRight (𝓝 I) := by
  cases α with
  | infinity => exact ⟨trivial,fun t _ => h.1 t,h.2⟩
  | finite A => exact ⟨h.1,fun t ht k => h.2.1 t ⟨ht,k⟩,h.2.2⟩

-- 424:23-38 definition SplitEnds | (6.80) Two limits are required separately at any interior cut.
def p424_l23 (f : ℝ → ℝ) (α ω : EndPoint) (c I : ℝ) :=
  ∃ L R, LeftTail f α c L ∧ HasTail f c ω R ∧ I = L+R

lemma split_unique (h : p424_l23 f α ω x I) (k : p424_l23 f α ω y J) (l : x ≤ y) : I = J := by
  obtain ⟨L,R,A,B,rfl⟩ := h
  obtain ⟨M,N,C,D,rfl⟩ := k
  have W : y ∈ part x ω := ⟨l,D.1.1⟩
  have E := tendsto_nhds_unique (proposition_6_5_1_c B W).2 D.2
  have H : Tendsto (fun t => ∫ u in t..y, f u) α.fromRight (𝓝 (L+p380_l77 f x y)) := by
    apply (A.data.2.2.add_const _).congr'
    filter_upwards [earlier A.data.1] with t ht
    exact integral_add_adjacent_intervals (bridge (A.data.2.1 t ht.2 ht.1)).1
      (B.1.ordinary ⟨show x ≤ x from le_rfl,B.1.1⟩ W)
  linarith [tendsto_nhds_unique H C.data.2.2]

-- 424:39-41 claim IndependentCut | Moving a regular cut transfers equal and opposite finite increments.
theorem p424_l39 (h : p424_l23 f α ω x I) (k : p424_l23 f α ω y J) : I = J :=
  (le_total x y).elim (split_unique h k) (fun t => (split_unique k h t).symm)

private lemma glue_at_cut (h : Proper f a c) (k : Proper f c b) : Proper f a b := by
  obtain ⟨L,l⟩ := proposition_6_1_1 h
  obtain ⟨R,r⟩ := proposition_6_1_1 k
  apply (theorem_6_1 (h.1.trans k.1)).mpr
  refine ⟨⟨max L R,fun t ht => ?_⟩,?_⟩
  · rcases le_total t c with u|u
    · exact (l t ⟨ht.1,u⟩).trans (le_max_left _ _)
    exact (r t ⟨u,ht.2⟩).trans (le_max_right _ _)
  filter_upwards [spread_reg h,spread_reg k,Measure.ae_ne volume c,Measure.ae_ne volume b]
    with t p q n m ht
  rcases lt_or_gt_of_ne n with u|u
  · exact ((p ⟨ht.1,u.le⟩).continuousAt (Icc_mem_nhds ht.1 u)).continuousWithinAt
  exact ((q ⟨u,ht.2⟩).continuousAt (Icc_mem_nhds u (ht.2.lt_of_ne m))).continuousWithinAt

-- 424:39-41 claim MoveCut | Existence at one cut also supplies both limits at every other interior cut.
theorem p424_l39_transfer (h : p424_l23 f α ω x I) (l : y ∈ α.above) (r : y ∈ ω.below) :
    p424_l23 f α ω y I := by
  obtain ⟨L,R,A,B,rfl⟩ := h
  have C (a b : ℝ) (ha : a ∈ α.above) (hb : b ∈ ω.below) (e : a < b) : Proper f a b := by
    rcases le_or_gt b x with u|u
    · exact proposition_6_1_4_d (A.data.2.1 a ha (e.trans_le u)) le_rfl u e
    rcases le_or_gt x a with w|w
    · exact proposition_6_1_4_d (B.1.2 b hb u) w le_rfl e
    exact glue_at_cut (A.data.2.1 a ha w) (B.1.2 b hb u)
  have M : IntervalIntegrable f volume x y := by
    rcases lt_trichotomy x y with u|u|u
    · exact (bridge (B.1.2 y r u)).1
    · simp [u]
    exact (bridge (A.data.2.1 y l u)).1.symm
  let J := ∫ t in x..y, f t
  have H : Tendsto (fun a => ∫ t in a..y, f t) α.fromRight (𝓝 (L+J)) := by
    apply (A.data.2.2.add_const J).congr'
    filter_upwards [earlier A.data.1] with t ht
    exact integral_add_adjacent_intervals (bridge (A.data.2.1 t ht.2 ht.1)).1 M
  refine ⟨L+J,R-J,?_,⟨⟨r,fun b hb => C y b l hb⟩,?_⟩,by ring⟩
  · cases α with
    | finite a => exact ⟨l,fun t ht => C t y ht.1 r ht.2,H⟩
    | infinity => exact ⟨fun t => C t y trivial r,H⟩
  apply (B.2.sub_const J).congr'
  filter_upwards [later r] with t ht
  have E := integral_add_adjacent_intervals M (bridge (C y t l ht.2 ht.1)).1
  unfold p380_l77 J; linarith
abbrev MoveCut := @p424_l39_transfer

-- 424:42-64 example ImproperSemicircle | Separate one-sided arcsine limits, meeting at the top of the semicircle.
theorem example_6_5_13 : p424_l23 arcDensity (.finite (-1)) (.finite 1) 0 π := by
  have h : (-1:ℝ) < 0 := by norm_num
  refine ⟨π/2,π/2,⟨h,fun t ht => (p400_l34 ht.1 one_pos ht.2).1,?_⟩,
    p415_l56_finite.mpr ⟨one_pos,fun t ht => (p400_l34 h ht.2 ht.1).1,?_⟩,by ring⟩
  · have T : Tendsto (fun t => arcsin 0-arcsin t) (𝓝[>] (-1:ℝ)) (𝓝 (π/2)) := by
      simpa [arcsin_neg_one] using (continuous_arcsin.continuousWithinAt (x := -1)
        (s := Ioi (-1))).const_sub (arcsin 0)
    apply T.congr'
    filter_upwards [earlier (α := .finite (-1)) (x := 0) h] with t ht
    exact (p400_l34 ht.2 one_pos ht.1).2.symm
  have T : Tendsto (fun t => arcsin t-arcsin 0) (𝓝[<] (1:ℝ)) (𝓝 (π/2)) := by
    simpa using (continuous_arcsin.continuousWithinAt (x := 1) (s := Iio 1)).sub_const (arcsin 0)
  apply T.congr'
  filter_upwards [later (ω := .finite 1) (a := 0) (show (0:ℝ) < 1 from one_pos)] with t ht
  exact (p400_l34 h ht.2 ht.1).2.symm

def bell (t : ℝ) := exp (-(t^2))
lemma bell_integrable : Integrable bell := by
  change Integrable (fun t : ℝ => exp (-(t^2)))
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
lemma bell_integral : (∫ t, bell t) = √π := by simpa [bell] using integral_gaussian 1

-- 424:65-70 example EulerPoisson | Use independent limits, not just a symmetric exhaustion.
theorem example_6_5_14 : p424_l23 bell .infinity .infinity 0 (√π) := by
  letI : EndPoint.infinity.near.IsCountablyGenerated := by change (atTop : Filter ℝ).IsCountablyGenerated; infer_instance
  have C : Continuous bell := by unfold bell; fun_prop
  refine ⟨_,_,⟨fun t ht => corollary_6_1_1 ht C.continuousOn,
    intervalIntegral_tendsto_integral_Iic 0 bell_integrable.integrableOn tendsto_id⟩,
    ⟨localContinuous (by trivial) C.continuousOn,
    intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 bell_integrable.integrableOn tendsto_id⟩,?_⟩
  rw [integral_Iic_add_Ioi bell_integrable.integrableOn bell_integrable.integrableOn,bell_integral]

-- 425:4-19 example IncompatiblePowers | The two conditions on p cannot hold together at the split 1.
theorem example_6_5_15 (p I : ℝ) : ¬ p424_l23 (reciprocalPower p) (.finite 0) .infinity 1 I := by
  rintro ⟨L,R,h,k,_⟩
  exact (example_6_5_2.mp h).1.asymm (example_6_5_1.mp k).1

-- 425:20-43 example SinePowerBothEnds | Above one use Dirichlet. Near zero dominate by t^(1−p), integrable for p<2.
theorem example_6_5_16 (l : 0 < p) (r : p < 2) :
    ∃ I, p424_l23 (fun x => sin x/x^p) (.finite 0) .infinity 1 I := by
  obtain ⟨R,K⟩ := trigPower one_pos l continuous_sin (sinBound _)
  let F := fun x : ℝ => sin x/x^p
  have C (t : ℝ) (ht : 0 < t) : ContinuousAt F t :=
    continuous_sin.continuousAt.div (continuousAt_id.rpow_const (Or.inl ht.ne'))
      (rpow_pos_of_pos ht _).ne'
  have B : IntervalIntegrable F volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    have U : IntegrableOn (fun t : ℝ => t^(1-p)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_rpow' (by linarith))
    apply U.mono' ((show ContinuousOn F (Ioc 0 1) from fun t ht =>
      (C t ht.1).continuousWithinAt).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [F]; rw [Real.norm_eq_abs,abs_div,abs_of_pos (rpow_pos_of_pos ht.1 _),rpow_sub ht.1,rpow_one]
    exact div_le_div_of_nonneg_right (by simpa [abs_of_pos ht.1] using (abs_sin_le_abs (x := t)))
      (rpow_pos_of_pos ht.1 _).le
  exact ⟨_,_,R,leftLimit one_pos (fun x hx => corollary_6_1_1 hx.2 fun t ht =>
    (C t (hx.1.trans_le ht.1)).continuousWithinAt) B,K,rfl⟩

-- 425:35-41 estimate SinePowerEquivalent | The ratio is sinc, independently of the power.
theorem p425_l35 (p : ℝ) :
    Tendsto (fun t : ℝ => (sin t/t^p)/(1/t^(p-1))) (𝓝[>] 0) (𝓝 1) := by
  have S : Tendsto sinc (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_sinc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
  rw [sinc_of_ne_zero h.ne',one_div (t^(p-1)),div_inv_eq_mul,rpow_sub h,rpow_one]
  field_simp [(rpow_pos_of_pos h p).ne']
abbrev SinePowerEquivalent := @p425_l35

-- 425:44-56 definition InteriorSingularity | (6.81) Each independent half must converge.
def p425_l44 (f : ℝ → ℝ) (a b c I : ℝ) :=
  ∃ L R, definition_6_5_2 f a c L ∧ p414_l58 f c b R ∧ I = L+R

-- 425:57-61 example InteriorRoot | Reflect the left piece and use the lower-end power computation.
theorem example_6_5_17 : p425_l44 (fun t => 1/√|t|) (-1) 1 0 4 := by
  let g := fun t : ℝ => 1/√|t|
  have P : p414_l58 (reciprocalPower (1/2)) 0 1 2 := example_6_5_2.mpr (by norm_num)
  have C (x : ℝ) (h : x ≠ 0) : ContinuousAt g x :=
    continuousAt_const.div continuousAt_id.abs.sqrt (sqrt_pos.mpr (abs_pos.mpr h)).ne'
  have T : Tendsto (fun x => ∫ t in x..1, g t) (𝓝[>] 0) (𝓝 2) := by
    apply P.2.2.congr'
    filter_upwards [earlier (α := .finite 0) (x := 1) (show (0:ℝ) < 1 from one_pos)] with x hx
    apply integral_congr; rw [uIcc_of_le hx.1.le]
    intro t ht; simp [g,reciprocalPower,sqrt_eq_rpow,abs_of_pos ((show 0 < x from hx.2).trans_le ht.1)]
  refine ⟨2,2,⟨by norm_num,fun _ ht => corollary_6_1_1 ht.1 fun t hp =>
    (C _ (hp.2.trans_lt ht.2).ne).continuousWithinAt,?_⟩,⟨one_pos,fun _ ht =>
    corollary_6_1_1 ht.2 fun t hp => (C _ (ht.1.trans_le hp.1).ne').continuousWithinAt,T⟩,by norm_num⟩
  have L : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_neg.continuousWithinAt (x := (0:ℝ)) (s := Iio 0)).tendsto,
      (show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).mono fun t ht => neg_pos.mpr ht⟩
  apply (T.comp L).congr'
  exact Eventually.of_forall fun x => by simpa [g,p380_l77] using integral_comp_neg (a := -1) (b := x) g |>.symm

-- 425:62-66 example InteriorPole | A divergent right piece suffices, regardless of cancellation.
theorem example_6_5_18 (I : ℝ) : ¬ p425_l44 (fun t => 1/t) (-1) 1 0 I := by
  rintro ⟨_,R,_,K,_⟩
  have P : p414_l58 (reciprocalPower 1) 0 1 R := by
    change p414_l58 (fun t => 1/t^(1:ℝ)) 0 1 R
    simpa only [rpow_one] using K
  exact lt_irrefl _ (example_6_5_2.mp P).1

-- 425:67-426:7 definition PrincipalInterior | (6.82) Use a common radius rather than independent cutoffs.
def p425_l67 (f : ℝ → ℝ) (a b c I : ℝ) :=
  a < c ∧ c < b ∧ (∀ x ∈ Ioo a c, Proper f a x) ∧ (∀ x ∈ Ioo c b, Proper f x b) ∧
  Tendsto (fun δ => (∫ t in a..(c-δ), f t)+(∫ t in (c+δ)..b, f t)) (𝓝[>] 0) (𝓝 I)

-- 426:9-14 example PrincipalPole | Odd cancellation under symmetric deletion.
theorem example_6_5_19 : p425_l67 (fun t => 1/t) (-1) 1 0 0 := by
  refine ⟨by norm_num,one_pos,fun x hx => corollary_6_1_1 hx.1 (continuousOn_const.div
    continuousOn_id (fun t ht => (ht.2.trans_lt hx.2).ne)),fun x hx => corollary_6_1_1 hx.2
    (continuousOn_const.div continuousOn_id (fun t ht => (hx.1.trans_le ht.1).ne')),?_⟩
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun δ => by
    have E := integral_comp_neg (a := δ) (b := 1) (fun t : ℝ => 1/t)
    simp only [div_neg,intervalIntegral.integral_neg] at E
    simp only [div_neg,one_div] at E
    simp only [zero_sub,zero_add,one_div]
    linarith

-- 426:15-25 definition PrincipalInfinity | (6.83) Centered exhaustion of the line, with every compact integral proper.
def p426_l15 (f : ℝ → ℝ) (I : ℝ) :=
  OnCompacts f ∧ Tendsto (fun R => ∫ t in -R..R, f t) atTop (𝓝 I)

-- 426:26-30 example PrincipalLinear | Every symmetric truncation vanishes.
theorem example_6_5_20 : p426_l15 id 0 := by
  refine ⟨continuousLocal continuous_id,tendsto_const_nhds.congr' ?_⟩
  exact Eventually.of_forall fun t => by simp [integral_id]

-- 426:31-35 definition FinitelySingular | Each regular component has its own interior cut; adjacent components share only a singular boundary.
def p426_l31 (n : ℕ) (f : ℝ → ℝ) (l r : Fin n → EndPoint) (x : Fin n → ℝ) (I : ℝ) :=
  0 < n ∧ (∀ i j : Fin n, j.val = i.val+1 → ∃ c, r i = .finite c ∧ l j = .finite c) ∧
    ∃ v : Fin n → ℝ, (∀ i, p424_l23 f (l i) (r i) (x i) (v i)) ∧ I = ∑ i, v i

-- 426:36-37 claim FiniteCutIndependence | Change all regular cuts independently, with the singular endpoints fixed.
theorem p426_l36 {n : ℕ} {l r : Fin n → EndPoint} {x y : Fin n → ℝ}
    (h : p426_l31 n f l r x I) (k : p426_l31 n f l r y J) : I = J := by
  obtain ⟨_,_,v,H,rfl⟩ := h
  obtain ⟨_,_,w,U,rfl⟩ := k
  exact Finset.sum_congr rfl fun i _ => p424_l39 (H i) (U i)

-- 426:36-37 claim MoveAllCuts | Every component permits an arbitrary new regular cut.
theorem p426_l36_transfer {n : ℕ} {l r : Fin n → EndPoint} {x y : Fin n → ℝ}
    (h : p426_l31 n f l r x I) (k : ∀ i, y i ∈ (l i).above ∩ (r i).below) :
    p426_l31 n f l r y I := by
  obtain ⟨N,A,v,H,rfl⟩ := h
  exact ⟨N,A,v,fun i => p424_l39_transfer (H i) (k i).1 (k i).2,rfl⟩
abbrev MoveAllCuts := @p426_l36_transfer

-- 426:38-53 example LogarithmicIntegral | Exclude x=1. Use 1/log t extended by zero at t=0.
def example_6_5_21 (x I : ℝ) :=
  (x ∈ Ioo (0:ℝ) 1 ∧ p414_l58 (fun t => 1/log t) 0 x I) ∨
    (1 < x ∧ p425_l67 (fun t => 1/log t) 0 x 1 I)

abbrev SplitEnds := @p424_l23
abbrev IndependentCut := @p424_l39
abbrev ImproperSemicircle := @example_6_5_13
abbrev EulerPoisson := @example_6_5_14
abbrev IncompatiblePowers := @example_6_5_15
abbrev SinePowerBothEnds := @example_6_5_16
abbrev InteriorSingularity := @p425_l44
abbrev InteriorRoot := @example_6_5_17
abbrev InteriorPole := @example_6_5_18
abbrev PrincipalInterior := @p425_l67
abbrev PrincipalPole := @example_6_5_19
abbrev PrincipalInfinity := @p426_l15
abbrev PrincipalLinear := @example_6_5_20
abbrev FinitelySingular := @p426_l31
abbrev FiniteCutIndependence := @p426_l36
abbrev LogarithmicIntegral := @example_6_5_21
end
end Zorich.MathematicalAnalysis1.Chapter06
