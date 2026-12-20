import Trench.IntroductionToRealAnalysis.Chapter02.Differentiation

/-! §2.3. Locality, quotient limits without a derivative ratio rule, endpoint recovery. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real Lebl.BasicAnalysis1.Chapter04
variable {f g F : ℝ → ℝ} {a b c d e : ℝ}

-- @93:32-39 CharacterizeTangentByError
theorem exercise_2_3_1 : HasDerivAt f d c ↔ p084_l21 f c d := by
  rw [hasDerivAt_iff_tendsto_slope]
  have k : (fun x => (f x-(f c+d*(x-c)))/(x-c)) =ᶠ[𝓝[≠] c] fun x => slope f c x-d := by
    filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ c)
    rw [slope_def_field]; field_simp [sub_ne_zero.mpr h]; ring
  unfold p084_l21; rw [tendsto_congr' k]
  exact ⟨fun h => by simpa using h.sub_const d,fun h => by simpa using h.add_const d⟩

-- @92:29-30 TangentParallelToChord
theorem p092_l29 (p : a < b) (u : ContinuousOn f (Icc a b)) (v : InteriorD f F a b) :
    ∃ x ∈ Ioo a b, p084_l21 f x ((f b-f a)/(b-a)) := by
  obtain ⟨x,h,e⟩ := theorem_2_3_11 p u v
  exact ⟨x,h,exercise_2_3_1.mp ((v x h).congr_deriv e)⟩

-- @94:3-8 RemovableSlopeCriterion
theorem exercise_2_3_2 {D : Set ℝ} (h : D ∈ 𝓝 c) :
    DifferentiableAt ℝ f c ↔ p067_l12_defect (D \ {c}) (slope f c) c := by
  have punct : D \ {c} ∈ 𝓝[≠] c :=
    inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  constructor
  · intro d
    exact ⟨fun t => (mem_of_mem_nhds t.1).2 rfl,
      _,punct,hasDerivAt_iff_tendsto_slope.mp d.hasDerivAt⟩
  · rintro ⟨_,_,_,t⟩
    exact (hasDerivAt_iff_tendsto_slope.mpr t).differentiableAt

-- @94:9-11 CrossingAtPositiveDerivative
theorem exercise_2_3_3 (h : HasDerivAt f d c) (p : 0 < d) :
    ∃ δ > 0, (∀ x ∈ Ioo (c-δ) c, f x < f c) ∧ (∀ x ∈ Ioo c (c+δ), f c < f x) := by
  obtain ⟨E,u,z,w⟩ := lemma_2_3_2 h
  obtain ⟨δ,e,m⟩ := Metric.mem_nhds_iff.mp (u (Ioi_mem_nhds (show -d < E c by linarith)))
  have t (x : ℝ) (l : c-δ < x) (r : x < c+δ) : 0 < d + E x := by
    have k : -d < E x := m (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    linarith
  refine ⟨δ,e,fun x hx => ?_,fun x hx => ?_⟩
  · rw [w x]; exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
      (t x hx.1 (by linarith [hx.2])) (sub_neg.mpr hx.2))
  · rw [w x]; exact lt_add_of_pos_right _ (mul_pos (t x (by linarith [hx.1]) hx.2) (sub_pos.mpr hx.1))

def joinAt (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x ≤ c then f x else g x

-- @94:20-26 DifferentiateAwayFromJoin
theorem exercise_2_3_4_a :
    (a < c → HasDerivAt f d a → HasDerivAt (joinAt c f g) d a) ∧
    (c < b → HasDerivAt g e b → HasDerivAt (joinAt c f g) e b) :=
  ⟨fun h u => u.congr_of_eventuallyEq (eventuallyEq_of_mem (Iio_mem_nhds h)
    fun _ p => if_pos (le_of_lt p)),fun h v => v.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds h) fun _ p => if_neg (not_le.mpr p))⟩

-- @94:27-29 MatchingValuesAndInwardSlopes
theorem exercise_2_3_4_b (v : ContinuousWithinAt g (Ioi c) c) :
    HasDerivAt (joinAt c f g) d c ↔ f c = g c ∧
      HasDerivWithinAt f d (Iic c) c ∧ HasDerivWithinAt g d (Ici c) c := by
  have l : EqOn (joinAt c f g) f (Iic c) := fun _ p => if_pos p
  have r : EqOn (joinAt c f g) g (Ioi c) := fun _ p => if_neg (not_le.mpr p)
  have t (h : f c = g c) : EqOn (joinAt c f g) g (Ici c) := by
    intro x hx; rcases (show c ≤ x from hx).eq_or_lt with e|e
    · subst x; exact (l (mem_Iic.mpr le_rfl)).trans h
    · exact r e
  constructor
  · intro h
    have k : f c = g c := (l (mem_Iic.mpr le_rfl)).symm.trans
      (tendsto_nhds_unique (h.continuousAt.continuousWithinAt (s := Ioi c)).tendsto
        (v.tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin (fun _ p => (r p).symm))))
    obtain ⟨s,w⟩ := p088_l26.mp h
    exact ⟨k,s.congr_of_mem (fun _ p => (l p).symm) (mem_Iic.mpr le_rfl),
      w.congr_of_mem (fun _ p => (t k p).symm) (mem_Ici.mpr le_rfl)⟩
  · rintro ⟨k,s,w⟩
    exact p088_l26.mpr ⟨s.congr_of_mem (fun _ p => l p) (mem_Iic.mpr le_rfl),
      w.congr_of_mem (fun _ p => t k p) (mem_Ici.mpr le_rfl)⟩

-- @94:32-34 DifferentiateCharacterByTranslation
theorem exercise_2_3_6 (u : HasDerivAt f d 0) (h : ∀ x y, f (x+y) = f x*f y) (x : ℝ) :
    HasDerivAt f (f x*d) x := by
  have t : HasDerivAt (fun y => y-x) 1 x := (hasDerivAt_id' x).sub_const x
  have k := ((show HasDerivAt f d (x-x) by simpa using u).comp (h := fun y => y-x) x t).const_mul (f x)
  simpa [Function.comp_def,← h] using k

-- @94:40-42 DifferentiateCircularAdditionSystem
theorem exercise_2_3_7_a (u : HasDerivAt f a 0) (v : HasDerivAt g b 0)
    (w : ∀ x y, f (x+y) = f x*f y-g x*g y) (z : ∀ x y, g (x+y) = g x*f y+f x*g y)
    (x : ℝ) : HasDerivAt f (a*f x-b*g x) x ∧ HasDerivAt g (b*f x+a*g x) x := by
  have t := (hasDerivAt_id' x).sub_const x
  have r := (show HasDerivAt f a (x-x) by simpa using u).comp (h := fun y => y-x) x t
  have s := (show HasDerivAt g b (x-x) by simpa using v).comp (h := fun y => y-x) x t
  have p := (r.const_mul (f x)).sub (s.const_mul (g x))
  have q := (r.const_mul (g x)).add (s.const_mul (f x))
  have i : (fun y => f x*f (y-x)-g x*g (y-x)) = f := by ext y; rw [← w,add_sub_cancel]
  have j : (fun y => g x*f (y-x)+f x*g (y-x)) = g := by ext y; rw [← z,add_sub_cancel]
  change HasDerivAt (fun y => f x*f (y-x)-g x*g (y-x)) _ _ at p
  change HasDerivAt (fun y => g x*f (y-x)+f x*g (y-x)) _ _ at q
  rw [i] at p; rw [j] at q
  exact ⟨p.congr_deriv (by ring),q.congr_deriv (by ring)⟩

-- @94:46-53 ZeroQuotientBySecants
theorem exercise_2_3_8_a {G : Filter ℝ} (n : G ≤ 𝓝[≠] c) (u : Tendsto (slope f c) G (𝓝 d))
    (v : Tendsto (slope g c) G (𝓝 e)) (p : f c = 0) (q : g c = 0) (w : e ≠ 0) :
    Tendsto (f/g) G (𝓝 (d/e)) ∧ ∀ᶠ x in G, g x ≠ 0 := by
  have k := v.eventually (isOpen_ne.mem_nhds w)
  refine ⟨(u.div v w).congr' ?_,?_⟩
  · filter_upwards [n self_mem_nhdsWithin] with x (hx : x ≠ c)
    simp [slope_def_field,p,q,div_div_div_cancel_right₀ (sub_ne_zero.mpr hx)]
  · filter_upwards [k] with x hx
    intro z; exact hx (by simp [slope_def_field,q,z])

-- @94:54-55 QuotientWithOneSidedSlopes
abbrev exercise_2_3_8_b := @exercise_2_3_8_a

-- @94:56-57 ProveSumRule
abbrev exercise_2_3_9 := @theorem_2_3_4_a

-- @95:3-4 ProveCorrectedDifferenceRule
abbrev exercise_2_3_10_corrected := @theorem_2_3_4_b_corrected

-- @95:5-6 ProveQuotientRule
abbrev exercise_2_3_11 := @theorem_2_3_4_d

-- @95:20-22 ConstantInnerFunctionAndFilledChain
theorem exercise_2_3_13 (u : HasDerivAt f d (g c)) (v : HasDerivAt g e c) :
    (∃ k : ℝ → ℝ, HasDerivAt k 0 c ∧ HasDerivAt id (1:ℝ) (k c) ∧
      ∀ x ≠ c, k x - k c = 0) ∧
    (∀ x ≠ c, slope (f ∘ g) c x = filledSlope f (g c) d (g x) * filledSlope g c e x) ∧
      HasDerivAt (f ∘ g) (d*e) c :=
  ⟨⟨fun _ => 0,hasDerivAt_const ..,hasDerivAt_id _,fun _ _ => sub_self _⟩,
    p159_l41 (v.hasDerivWithinAt (s := univ))
    (u.hasDerivWithinAt (s := univ)),theorem_2_3_5 u v⟩

theorem inwardInverseSlope (w : a < b) (m : StrictMonoOn f (Icc a b)) (u : ContinuousOn f (Icc a b))
    (v : InvOn g f (Icc a b) (Icc (f a) (f b))) (p : c ∈ Icc a b)
    (h : HasDerivWithinAt f d (Icc a b) c) (q : d ≠ 0) :
    HasDerivWithinAt g (1/d) (Icc (f a) (f b)) (f c) := by
  rw [← u.image_Icc_of_monotoneOn w.le m.monotoneOn]
  exact Lebl.BasicAnalysis1.Chapter04.lemma_4_4_1
    (.inl ⟨a,b,w,.inl rfl⟩) (.inl m) v.1 p h q

-- @95:23-26 InteriorInverseSlope
theorem exercise_2_3_14 (m : StrictMonoOn f (Icc a b)) (u : ContinuousOn f (Icc a b))
    (v : InvOn g f (Icc a b) (Icc (f a) (f b))) (p : c ∈ Ioo a b)
    (h : HasDerivAt f d c) (q : d ≠ 0) : HasDerivAt g (1/d) (f c) := by
  have s := Ioo_subset_Icc_self p
  have w := p.1.trans p.2
  have r := Icc_mem_nhds (m (left_mem_Icc.mpr w.le) s p.1) (m s (right_mem_Icc.mpr w.le) p.2)
  obtain ⟨k,_,_,_,t,z⟩ := theorem_2_2_15 w.le m u
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse
    ((t.congr (z g v.1).symm).continuousAt r) (by rwa [v.1 s]) q
    (eventually_of_mem r fun _ hx => v.2 hx)

-- @95:35-39 RightContinuityRecoversSlope
theorem exercise_2_3_15_c (p : a < b) (v : InteriorD f F a b)
    (t : Tendsto F (𝓝[>] a) (𝓝 d)) (k : ContinuousWithinAt f (Ici a) a) :
    HasDerivWithinAt f d (Ici a) a := by
  have u : ContinuousOn f (Ico a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x; exact k.mono (fun _ h => h.1)
    · exact (v x ⟨e,hx.2⟩).continuousAt.continuousWithinAt
  have z := (proposition_4_2_10 p v).1 u (t.mono_left (nhdsWithin_mono _ fun _ h => h.1.1))
  exact z.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p)))

-- @95:28-29 ExistingRightSlopesAgree
theorem exercise_2_3_15_a (p : a < b) (v : InteriorD f F a b)
    (t : Tendsto F (𝓝[>] a) (𝓝 d)) (k : HasDerivWithinAt f e (Ici a) a) : d = e :=
  tendsto_nhds_unique (p088_l11.1.mp (exercise_2_3_15_c p v t k.continuousWithinAt)) (p088_l11.1.mp k)

-- @95:30-34 StepSeparatesSlopeFromSlopeLimit
theorem exercise_2_3_15_b :
    let u := fun x : ℝ => if x ≤ 0 then (-1:ℝ) else 1
    (∀ x > 0, HasDerivAt u 0 x) ∧ Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) ∧
      ¬ ∃ d, HasDerivWithinAt u d (Ici 0) 0 := by
  intro u
  have h (x : ℝ) (p : 0 < x) : HasDerivAt u 0 x :=
    (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds p) fun _ e => if_neg (not_le.mpr e))
  refine ⟨h,tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin
    fun x p => (h x p).deriv.symm),?_⟩
  rintro ⟨d,k⟩
  have m : Tendsto u (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds.congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun x p => (if_neg (not_le.mpr p)).symm)
  have := tendsto_nhds_unique m (k.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  norm_num [u] at this

-- @95:40-42 BoundedDerivativesGiveFiniteEndpoints
theorem exercise_2_3_16 (p : a < b) (v : InteriorD f F a b) (k : p056_l11 F (Ioo a b)) :
    (∃ l, Tendsto f (𝓝[>] a) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[<] b) (𝓝 r) := by
  obtain ⟨M,w⟩ := k
  exact exercise_2_2_31_a p (Lebl.BasicAnalysis1.Chapter03.proposition_3_4_8
    ⟨M,boundedSlopes ordConnected_Ioo (fun x hx => (v x hx).hasDerivWithinAt) w⟩)

-- @95:61-62 SincAtZeroBySecants
theorem exercise_2_3_19_a : sinc 0 = 1 ∧ ContinuousAt sinc 0 := by
  refine ⟨sinc_zero,continuousAt_iff_punctured_nhds.mpr ?_⟩
  have t := (exercise_2_3_8_a le_rfl (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin 0))
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_id' (0:ℝ))) sin_zero rfl one_ne_zero).1
  rw [sinc_zero]; rw [cos_zero,div_one] at t
  exact t.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun x h => (sinc_of_ne_zero h).symm)

-- @95:66-67 SincEnergyIdentity
theorem p095_l66 (x : ℝ) :
    (x*sinc x)^2 + (sinc x + x*deriv sinc x)^2 = 1 := by
  by_cases p : x = 0
  · simp [p]
  have d := ((hasDerivAt_sin x).fun_div (hasDerivAt_id' x) p).congr_of_eventuallyEq
    (show sinc =ᶠ[𝓝 x] (fun y => sin y/y) from
      eventuallyEq_of_mem (isOpen_ne.mem_nhds p) fun _ e => sinc_of_ne_zero e)
  rw [d.deriv,sinc_of_ne_zero p]
  convert sin_sq_add_cos_sq x using 1
  field_simp
  ring

-- @95:63-67 SincStationaryMagnitude
theorem exercise_2_3_19_b (h : IsLocalExtr sinc c) : |sinc c| = 1/√(1+c^2) := by
  by_cases p : c = 0
  · simp [p]
  have d := ((hasDerivAt_sin c).fun_div (hasDerivAt_id' c) p).congr_of_eventuallyEq
    (show sinc =ᶠ[𝓝 c] (fun x => sin x/x) from
      eventuallyEq_of_mem (isOpen_ne.mem_nhds p) fun _ e => sinc_of_ne_zero e)
  have w := (div_eq_zero_iff.mp (h.hasDerivAt_eq_zero d)).resolve_right (pow_ne_zero _ p)
  have q : sin c = cos c*c := by linarith
  rw [sinc_of_ne_zero p,q,mul_div_cancel_right₀ _ p,eq_div_iff (by positivity)]
  have r := sin_sq_add_cos_sq c; rw [q] at r
  have k : (|cos c| * √(1+c^2))^2 = 1 := by
    rw [mul_pow,sq_abs,sq_sqrt (by positivity)]; nlinarith
  nlinarith [show 0 ≤ |cos c| * √(1+c^2) by positivity]

-- @95:68-69 SincBoundEquality
theorem exercise_2_3_19_c (x : ℝ) : |sinc x| ≤ 1 ∧ (|sinc x| = 1 ↔ x = 0) := by
  refine ⟨abs_sinc_le_one _,?_⟩
  by_cases p : x = 0
  · simp [p]
  rw [sinc_of_ne_zero p,abs_div]
  exact iff_of_false (div_lt_one (abs_pos.mpr p) |>.mpr (abs_sin_lt_abs p) |>.ne) p

-- @96:19-24 CountZerosWithMultiplicity
def p096_l19 (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :=
  ∃ (s : Finset ℝ) (m : ℝ → ℕ), (∑ x ∈ s, m x) = n ∧ ∀ x ∈ s, x ∈ S ∧ 0 < m x ∧
    ∀ j < m x, p082_l40 j f x ∧ iteratedDeriv j f x = 0

-- @96:27-29 NoDerivativeJumps
theorem exercise_2_3_22 (v : InteriorD f F a b) (p : c ∈ Ioo a b)
    (l : Tendsto F (𝓝[<] c) (𝓝 d)) (r : Tendsto F (𝓝[>] c) (𝓝 e)) :
    d = F c ∧ e = F c := by
  have q : HasDerivWithinAt f d (Ioc a c) c := (proposition_4_2_10 p.1
    (f := f) (F := F) (fun x h => v x ⟨h.1,h.2.trans p.2⟩)).2
    (fun x h => (v x ⟨h.1,h.2.trans_lt p.2⟩).continuousAt.continuousWithinAt)
    (l.mono_left (nhdsWithin_mono _ fun _ h => h.1.2))
  have t : HasDerivWithinAt f d (Iic c) c := q.mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds p.1)) self_mem_nhdsWithin)
  exact ⟨tendsto_nhds_unique (p088_l11.2.mp t) (p088_l11.2.mp (v c p).hasDerivWithinAt),
    exercise_2_3_15_a p.2 (fun x h => v x ⟨p.1.trans h.1,h.2⟩) r (v c p).hasDerivWithinAt⟩

abbrev CharacterizeTangentByError := @exercise_2_3_1
abbrev TangentParallelToChord := @p092_l29
abbrev RemovableSlopeCriterion := @exercise_2_3_2
abbrev CrossingAtPositiveDerivative := @exercise_2_3_3
abbrev DifferentiateAwayFromJoin := @exercise_2_3_4_a
abbrev MatchingValuesAndInwardSlopes := @exercise_2_3_4_b
abbrev DifferentiateCharacterByTranslation := @exercise_2_3_6
abbrev DifferentiateCircularAdditionSystem := @exercise_2_3_7_a
abbrev ZeroQuotientBySecants := @exercise_2_3_8_a
abbrev QuotientWithOneSidedSlopes := @exercise_2_3_8_b
abbrev ProveSumRule := @exercise_2_3_9
abbrev ProveCorrectedDifferenceRule := @exercise_2_3_10_corrected
abbrev ProveQuotientRule := @exercise_2_3_11
abbrev ConstantInnerFunctionAndFilledChain := @exercise_2_3_13
abbrev InteriorInverseSlope := @exercise_2_3_14
abbrev RightContinuityRecoversSlope := @exercise_2_3_15_c
abbrev ExistingRightSlopesAgree := @exercise_2_3_15_a
abbrev StepSeparatesSlopeFromSlopeLimit := @exercise_2_3_15_b
abbrev BoundedDerivativesGiveFiniteEndpoints := @exercise_2_3_16
abbrev SincAtZeroBySecants := @exercise_2_3_19_a
abbrev SincEnergyIdentity := @p095_l66
abbrev SincStationaryMagnitude := @exercise_2_3_19_b
abbrev SincBoundEquality := @exercise_2_3_19_c
abbrev CountZerosWithMultiplicity := @p096_l19
abbrev NoDerivativeJumps := @exercise_2_3_22

end
end Trench.IntroductionToRealAnalysis.Chapter02
