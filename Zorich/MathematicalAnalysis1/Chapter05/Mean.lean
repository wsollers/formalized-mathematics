import Zorich.MathematicalAnalysis1.Chapter05.RuleProblems
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Filter Topology Set Chapter03
variable {E : Set ℝ} {a b d : ℝ} {f g : ℝ → ℝ}

-- 232:60-63 definition LocalExtremalPair | Use relative neighborhoods for maxima and minima at members.
abbrev definition_5_3_1 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) := (IsLocalMaxOn f E a,IsLocalMinOn f E a)

-- 232:64-67 definition StrictExtremalPair | Strict inequalities use deleted neighborhoods.
def definition_5_3_2 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  ((∀ᶠ x in approach E a, f x < f a),(∀ᶠ x in approach E a, f a < f x))

-- 233:5-6 definition LocalExtremum | Either orientation, including points on a plateau.
abbrev definition_5_3_3 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) := IsLocalExtrOn f E a

-- 233:4-13 figure CappedSquare | Fig. 5.8 on the ray starting at −1.
def figure_5_8 (x : ℝ) := if x < 2 then x^2 else 4

-- 233:7-19 example PlateauExtrema | Strict endpoint maximum and central minimum; weak maximum at the join and both extrema farther right.
theorem example_5_3_1 :
    (definition_5_3_2 figure_5_8 (Ici (-1)) (-1)).1 ∧
    (definition_5_3_2 figure_5_8 (Ici (-1)) 0).2 ∧
    IsLocalMaxOn figure_5_8 (Ici (-1)) 2 ∧
    ∀ x > 2, IsLocalMaxOn figure_5_8 (Ici (-1)) x ∧ IsLocalMinOn figure_5_8 (Ici (-1)) x := by
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by norm_num : (-1:ℝ)<0))] with x hx h
    have p : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
    norm_num [figure_5_8,show x < 2 from lt_trans h (by norm_num)]
    rw [abs_of_neg h]; linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have p : x ≠ 0 := hx.2
    norm_num [figure_5_8]; split_ifs <;> nlinarith [sq_pos_of_ne_zero p]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : -1 ≤ x)
    norm_num [figure_5_8]; split_ifs <;> nlinarith
  intro x hx
  have e : ∀ᶠ y in 𝓝[Ici (-1)] x, figure_5_8 y = figure_5_8 x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y (hy : 2 < y)
    simp [figure_5_8,hx.not_gt,hy.not_gt]
  exact ⟨e.mono fun _ p => p.le,e.mono fun _ p => p.ge⟩

-- 233:26-30 definition InteriorExtremum | Accumulation from both sides suffices, not necessarily an ambient interval.
def definition_5_3_4 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  a ∈ E ∧ IsLocalExtrOn f E a ∧ (𝓝[E ∩ Iio a] a).NeBot ∧ (𝓝[E ∩ Ioi a] a).NeBot

-- 233:20-25 The phase is near a strict cosine peak after translation.
private theorem phasePeak (u : ℝ) (h : sin u = 1 ∨ sin u = -1) :
    definition_5_3_4 (fun x => sin (1/x)) {0}ᶜ u⁻¹ ∧
    (∀ᶠ x in approach {0}ᶜ u⁻¹, sin (1/x) = sin u * cos (x⁻¹-u) ∧ cos (x⁻¹-u) < 1) := by
  have ne : u ≠ 0 := by rintro rfl; norm_num at h
  have he : ({0}ᶜ : Set ℝ) ∈ 𝓝 u⁻¹ := isOpen_compl_singleton.mem_nhds (inv_ne_zero ne)
  have eq : sin (1/u⁻¹) = sin u := by simp
  have extr : IsLocalExtrOn (fun x => sin (1/x)) {0}ᶜ u⁻¹ := by
    rcases h with p|p
    · exact Or.inr (Eventually.of_forall fun x => (sin_le_one _).trans (eq.trans p).ge)
    exact Or.inl (Eventually.of_forall fun x => (eq.trans p).le.trans (neg_one_le_sin _))
  have sides (S : Set ℝ) : 𝓝[{0}ᶜ ∩ S] u⁻¹ = 𝓝[S] u⁻¹ := by
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds he)
  refine ⟨⟨inv_ne_zero ne,extr,by rw [sides]; infer_instance,by rw [sides]; infer_instance⟩,?_⟩
  have z : cos u = 0 := by
    rcases h with e|e <;> nlinarith [sin_sq_add_cos_sq u]
  have near : ∀ᶠ x in 𝓝 u⁻¹, |x⁻¹-u| < π :=
    ((continuousAt_inv₀ (inv_ne_zero ne)).sub continuousAt_const).abs.eventually
      (gt_mem_nhds (by simpa using pi_pos))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds near] with x hx e
  have neq : x⁻¹ ≠ u := fun E => hx.2 (by simpa using congrArg Inv.inv E)
  constructor
  · rw [one_div,← sub_add_cancel x⁻¹ u,sin_add,z,mul_zero,zero_add,mul_comm,sub_add_cancel]
  have lt := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) e.le (abs_pos.mpr (sub_ne_zero.mpr neq))
  simpa using lt

theorem example_5_3_2 (k : ℤ) :
    let u := π/2 + k*(2*π)
    let v := -(π/2) + k*(2*π)
    let f := fun x : ℝ => sin (1/x)
    definition_5_3_4 f {0}ᶜ u⁻¹ ∧ (definition_5_3_2 f {0}ᶜ u⁻¹).1 ∧
    definition_5_3_4 f {0}ᶜ v⁻¹ ∧ (definition_5_3_2 f {0}ᶜ v⁻¹).2 := by
  intro u v f
  have p : sin u = 1 := by unfold u; rw [sin_add_int_mul_two_pi,sin_pi_div_two]
  have q : sin v = -1 := by unfold v; rw [sin_add_int_mul_two_pi,sin_neg,sin_pi_div_two]
  obtain ⟨a,b⟩ := phasePeak u (.inl p)
  obtain ⟨c,d⟩ := phasePeak v (.inr q)
  refine ⟨a,?_,c,?_⟩
  · filter_upwards [b] with x hx
    change sin (1/x) < sin (1/u⁻¹)
    rw [hx.1,p,one_div,inv_inv,p,one_mul]
    exact hx.2
  filter_upwards [d] with x hx
  change sin (1/v⁻¹) < sin (1/x)
  rw [hx.1,q,one_div,inv_inv,q,neg_one_mul]
  exact neg_lt_neg hx.2

abbrev ReciprocalSineExtrema := @example_5_3_2

-- 233:31-234:22 lemma RelativeFermat | Opposite one-sided slope signs force a horizontal tangent and zero velocity at reversal.
theorem lemma_5_3_1 (h : definition_5_3_4 f E a) (u : HasDerivWithinAt f d E a) : d = 0 := by
  obtain ⟨ha,k,l,r⟩ := h
  letI := l
  letI := r
  have L := (definition_5_1_1.mp u).mono_left (nhdsWithin_mono a (show E ∩ Iio a ⊆ E \ {a}
    from fun x hx => ⟨hx.1,ne_of_lt hx.2⟩))
  have R := (definition_5_1_1.mp u).mono_left (nhdsWithin_mono a (show E ∩ Ioi a ⊆ E \ {a}
    from fun x hx => ⟨hx.1,ne_of_gt hx.2⟩))
  rcases k with k|k
  · refine le_antisymm (le_of_tendsto L ?_) (ge_of_tendsto R ?_)
    · filter_upwards [self_mem_nhdsWithin,k.filter_mono (nhdsWithin_mono a inter_subset_left)]
        with x hx h using div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (le_of_lt hx.2))
    filter_upwards [self_mem_nhdsWithin,k.filter_mono (nhdsWithin_mono a inter_subset_left)]
      with x hx h using div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_lt hx.2))
  refine le_antisymm (le_of_tendsto R ?_) (ge_of_tendsto L ?_)
  · filter_upwards [self_mem_nhdsWithin,k.filter_mono (nhdsWithin_mono a inter_subset_left)]
      with x hx h using div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (le_of_lt hx.2))
  filter_upwards [self_mem_nhdsWithin,k.filter_mono (nhdsWithin_mono a inter_subset_left)]
    with x hx h using div_nonneg_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (le_of_lt hx.2))

-- 233:33-42 open claim p233_l35 | The error coefficient must vanish as h approaches zero, not as h approaches the point x.
-- 233:33-42 counterexample DisplacedErrorLimit | At the minimum x=1 of (x−1)² the error coefficient h tends to one as h tends to x.
theorem p233_l35_obstruction :
    IsMinOn (fun x : ℝ => (x-1)^2) univ 1 ∧
    HasDerivAt (fun x : ℝ => (x-1)^2) 0 1 ∧
    (∀ h : ℝ, ((1+h)-1)^2-(1-1)^2 = (0+h)*h) ∧
    ¬ Tendsto (fun h : ℝ => h) (𝓝[≠] 1) (𝓝 0) := by
  refine ⟨fun x _ => by simp [sq_nonneg],?_,fun h => by ring,?_⟩
  · simpa [Pi.pow_def] using ((hasDerivAt_id' (1:ℝ)).sub_const 1).pow 2
  intro h
  exact one_ne_zero (tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h)

-- 234:14-17 counterexample EndpointFermat | The strict endpoint maximum has nonzero relative derivative.
theorem p234_l14 : HasDerivWithinAt figure_5_8 (-2) (Ici (-1)) (-1) := by
  apply HasDerivAt.hasDerivWithinAt
  have h : HasDerivAt (fun x : ℝ => x^2) (-2) (-1) := by simpa using hasDerivAt_pow 2 (-1:ℝ)
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (-1:ℝ) < 2)] with x hx using if_pos hx

-- 234:25-34 proposition RolleStationary | Rolle gives a genuine derivative zero in the open interval.
theorem proposition_5_3_1 (h : a < b) (c : ContinuousOn f (Icc a b))
    (u : DifferentiableOn ℝ f (Ioo a b)) (e : f a = f b) :
    ∃ t ∈ Ioo a b, HasDerivAt f 0 t := by
  obtain ⟨t,p,q⟩ := exists_deriv_eq_zero h c e
  exact ⟨t,p,q ▸ ((u t p).differentiableAt (isOpen_Ioo.mem_nhds p)).hasDerivAt⟩

-- 234:39-235:20 theorem LagrangeIncrement | Exact finite displacement by an interior derivative.
theorem theorem_5_3_1 (h : a < b) (c : ContinuousOn f (Icc a b))
    (u : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ t ∈ Ioo a b, f b-f a = deriv f t*(b-a) := by
  obtain ⟨t,p,q⟩ := exists_deriv_eq_slope f h c u
  exact ⟨t,p,((eq_div_iff (sub_pos.mpr h).ne').mp q).symm⟩

-- 235:4-30 figure MeanVelocity | Fig. 5.9: parallel chord and tangent, or equality with average velocity.
theorem figure_5_9 (h : a < b) (c : ContinuousOn f (Icc a b))
    (u : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ t ∈ Ioo a b, deriv f t = slope f a b := exists_deriv_eq_slope' f h c u

-- 235:31-236:8 counterexample CircularMeanFailure | One revolution has zero displacement but no zero velocity.
theorem p235_l31 (t : ℝ) : (cos (2*π),sin (2*π)) = (cos 0,sin 0) ∧
    HasDerivAt (fun s => (cos s,sin s)) (-sin t,cos t) t ∧ (-sin t)^2+cos t^2 = 1 :=
  ⟨by simp,(hasDerivAt_cos t).prodMk (hasDerivAt_sin t),by simpa using sin_sq_add_cos_sq t⟩

-- 236:9-29 claim DisplacementBound | Scalar projection gives a norm bound even when vector equality fails.
theorem p236_l09 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ → V} {M : ℝ} (h : a < b) (c : ContinuousOn r (Icc a b))
    (u : DifferentiableOn ℝ r (Ioo a b)) (k : ∀ t ∈ Ioo a b, ‖deriv r t‖ ≤ M) :
    ‖r b-r a‖ ≤ M*(b-a) := by
  obtain ⟨L,l,e⟩ := exists_dual_vector'' ℝ (r b-r a)
  have v : DifferentiableOn ℝ (L ∘ r) (Ioo a b) := L.differentiable.comp_differentiableOn u
  obtain ⟨t,p,q⟩ := theorem_5_3_1 h (L.continuous.comp_continuousOn c) v
  have j := L.hasFDerivAt.comp_hasDerivAt t ((u t p).differentiableAt (isOpen_Ioo.mem_nhds p)).hasDerivAt
  rw [j.deriv,Function.comp_apply,Function.comp_apply,← map_sub,e] at q
  change ‖r b-r a‖ = L (deriv r t)*(b-a) at q
  rw [q]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
  exact (le_abs_self _).trans ((L.le_opNorm _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) l).trans (k t p)))

-- 236:30-41 corollary MonotonicityFromSigns | Both orders and both strictness levels on an interval.
theorem corollary_5_3_1 (h : Convex ℝ E) (c : ContinuousOn f E)
    (u : DifferentiableOn ℝ f (interior E)) :
    ((∀ x ∈ interior E, 0 ≤ deriv f x) → MonotoneOn f E) ∧
    ((∀ x ∈ interior E, 0 < deriv f x) → StrictMonoOn f E) ∧
    ((∀ x ∈ interior E, deriv f x ≤ 0) → AntitoneOn f E) ∧
    ((∀ x ∈ interior E, deriv f x < 0) → StrictAntiOn f E) :=
  ⟨monotoneOn_of_deriv_nonneg h c u,strictMonoOn_of_deriv_pos h c,
    antitoneOn_of_deriv_nonpos h c u,strictAntiOn_of_deriv_neg h c⟩

-- 236:42-237:6 claim StrictSignInjection | A fixed strict sign gives injectivity; apply the interval inverse and reciprocal slope theorems.
theorem p236_l42 (h : Convex ℝ E) (c : ContinuousOn f E)
    (s : (∀ x ∈ interior E, 0 < deriv f x) ∨ (∀ x ∈ interior E, deriv f x < 0)) :
    InjOn f E := s.elim (fun p => (strictMonoOn_of_deriv_pos h c p).injOn)
      (fun p => (strictAntiOn_of_deriv_neg h c p).injOn)

-- 237:7-19 corollary ZeroRateCriterion | Derivative zero in the interior suffices even for endpoint comparisons.
theorem corollary_5_3_2 (c : ContinuousOn f (Icc a b)) :
    (∀ x ∈ Ioo a b, HasDerivAt f 0 x) ↔ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  constructor
  · intro h
    have k : DifferentiableOn ℝ f (interior (Icc a b)) := by
      rw [interior_Icc]; exact fun x hx => (h x hx).differentiableAt.differentiableWithinAt
    have u := corollary_5_3_1 (convex_Icc a b) c k
    have z : ∀ x ∈ interior (Icc a b), deriv f x = 0 := by
      rw [interior_Icc]; exact fun x hx => (h x hx).deriv
    have l := u.1 (fun x hx => (z x hx).ge)
    have r := u.2.2.1 (fun x hx => (z x hx).le)
    intro x hx y hy
    rcases le_total x y with e|e
    · exact le_antisymm (l hx hy e) (r hx hy e)
    exact le_antisymm (r hy hx e) (l hy hx e)
  intro h x hx
  apply (hasDerivAt_const x (f x)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using h y hy x (Ioo_subset_Icc_self hx)

-- 237:20-25 claim EqualRates | Two primitives on a closed interval differ by a constant.
theorem p237_l20 (c : ContinuousOn f (Icc a b)) (k : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ HasDerivAt g d x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x-g x = f y-g y := by
  apply (corollary_5_3_2 (c.sub k)).mp
  intro x hx; obtain ⟨d,p,q⟩ := h x hx; simpa using p.sub q

-- 237:26-238:10 proposition CauchyIncrement | Plane collinearity and the nonzero-denominator quotient. Identity abscissa recovers Lagrange.
theorem proposition_5_3_2 (h : a < b) (c : ContinuousOn f (Icc a b))
    (u : DifferentiableOn ℝ f (Ioo a b)) (k : ContinuousOn g (Icc a b))
    (v : DifferentiableOn ℝ g (Ioo a b)) :
    ∃ t ∈ Ioo a b, (g b-g a)*deriv f t = (f b-f a)*deriv g t ∧
      ((∀ z ∈ Ioo a b, deriv f z ≠ 0) → f a ≠ f b ∧ (g b-g a)/(f b-f a) = deriv g t/deriv f t) := by
  obtain ⟨t,p,q⟩ := exists_ratio_deriv_eq_ratio_slope f h c u g k v
  refine ⟨t,p,q,fun j => ?_⟩
  have ne : f a ≠ f b := by
    intro e; obtain ⟨x,hx,d⟩ := exists_deriv_eq_zero h c e; exact j x hx d
  exact ⟨ne,(div_eq_div_iff (sub_ne_zero.mpr ne.symm) (j t p)).mpr (by rwa [mul_comm (deriv g t)])⟩

-- 237:51-238:8 counterexample HelixDisplacement | Add a vertical time coordinate: one turn has vertical displacement and never a vertical velocity.
theorem p237_l51 (t : ℝ) : HasDerivAt (fun s => ((cos s,sin s),s)) ((-sin t,cos t),1) t ∧
    ((cos (2*π),sin (2*π)),2*π) - ((cos 0,sin 0),0) = ((0,0),2*π) ∧
    (-sin t,cos t) ≠ (0,0) := by
  refine ⟨(p235_l31 t).2.1.prodMk (hasDerivAt_id' t),by simp <;> rfl,fun e => ?_⟩
  simp at e; have p := (p235_l31 t).2.2; simp [e.1,e.2] at p

abbrev LocalExtremalPair := @definition_5_3_1
abbrev StrictExtremalPair := @definition_5_3_2
abbrev LocalExtremum := @definition_5_3_3
abbrev CappedSquare := @figure_5_8
abbrev PlateauExtrema := @example_5_3_1
abbrev InteriorExtremum := @definition_5_3_4
abbrev RelativeFermat := @lemma_5_3_1
abbrev DisplacedErrorLimit := @p233_l35_obstruction
abbrev EndpointFermat := @p234_l14
abbrev RolleStationary := @proposition_5_3_1
abbrev LagrangeIncrement := @theorem_5_3_1
abbrev MeanVelocity := @figure_5_9
abbrev CircularMeanFailure := @p235_l31
abbrev DisplacementBound := @p236_l09
abbrev MonotonicityFromSigns := @corollary_5_3_1
abbrev StrictSignInjection := @p236_l42
abbrev ZeroRateCriterion := @corollary_5_3_2
abbrev EqualRates := @p237_l20
abbrev CauchyIncrement := @proposition_5_3_2
abbrev HelixDisplacement := @p237_l51

end
end Zorich.MathematicalAnalysis1.Chapter05
