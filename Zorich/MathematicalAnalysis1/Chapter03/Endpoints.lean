import Zorich.MathematicalAnalysis1.Chapter03.Oscillation
import Zorich.MathematicalAnalysis1.Chapter03.Powers
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics

lemma reciprocalFar : Tendsto (fun x : ℝ => 1/x) (𝓝[≠] 0) infinityBase := by
  rw [← nhdsLT_sup_nhdsGT, infinityBase]
  simp only [one_div]
  exact tendsto_inv_nhdsLT_zero.sup_sup tendsto_inv_nhdsGT_zero |>.mono_right
    (le_of_eq (sup_comm _ _))

lemma farNe : ∀ᶠ x in infinityBase, x ≠ 0 :=
  infinityTest.mpr ⟨0,fun _ h => abs_pos.mp h⟩

lemma farInv : Tendsto (fun x : ℝ => 1/x) infinityBase (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,farNe.mono fun _ e => one_div_ne_zero e⟩
  simp only [one_div]
  exact tendsto_inv_atTop_zero.sup tendsto_inv_atBot_zero

-- 154:18-30 counterexample PositiveFloorFailure | A positive input below one does not yield a positive integer.
theorem p154_l18_obstruction : 0 < (1:ℝ)/2 ∧ ⌊(1:ℝ)/2⌋₊ = 0 := by norm_num

-- 154:18-30 correction PositiveFloorEventually | Use the map on the final ray starting at one.
theorem p154_l18_corrected : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop ∧
    ∀ x : ℝ, 1 ≤ x → 0 < ⌊x⌋₊ := ⟨tendsto_nat_floor_atTop,fun _ h => Nat.floor_pos.mpr h⟩

-- 154:31-83 claim EulerFloorComparison | Floor-based inner and outer approximants converge and enclose the real power.
theorem p154_l31 :
    Tendsto (fun x : ℝ => (1+1/((⌊x⌋₊:ℝ)+1))^⌊x⌋₊) atTop (𝓝 (exp 1)) ∧
    Tendsto (fun x : ℝ => (1+1/(⌊x⌋₊:ℝ))^(⌊x⌋₊+1)) atTop (𝓝 (exp 1)) ∧
    ∀ x : ℝ, 1 ≤ x → (1+1/((⌊x⌋₊:ℝ)+1))^⌊x⌋₊ < (1+1/x)^x ∧
      (1+1/x)^x < (1+1/(⌊x⌋₊:ℝ))^(⌊x⌋₊+1) := by
  have t := p154_l18_corrected.1
  have s := (tendsto_natCast_atTop_atTop (R := ℝ)).comp t
  have v : Tendsto (fun x : ℝ => 1+1/(⌊x⌋₊:ℝ)) atTop (𝓝 1) := by
    simpa [one_div] using (s.inv_tendsto_atTop.const_add (1:ℝ))
  have w : Tendsto (fun x : ℝ => 1+1/rank ⌊x⌋₊) atTop (𝓝 1) := by
    simpa using (example_3_1_1.1.comp t).const_add (1:ℝ)
  refine ⟨?_,?_,?_⟩
  · have e := (example_3_1_13.1.comp t).div w one_ne_zero
    rw [div_one] at e
    exact e.congr fun x => by
      simp only [Function.comp_apply,eLow,rank,pow_succ]
      exact mul_div_cancel_right₀ _ (by positivity)
  · have e := ((Real.tendsto_one_add_div_pow_exp 1).comp t).mul v
    simpa [Function.comp_def,pow_succ] using e
  intro x hx
  have p := p154_l18_corrected.2 x hx
  have q : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast p
  have l := Nat.floor_le (show 0 ≤ x by linarith)
  have u := Nat.lt_floor_add_one x
  have k : 0 < x := by linarith
  constructor
  · refine lt_of_lt_of_le (pow_lt_pow_left₀
      (add_lt_add_right (one_div_lt_one_div_of_lt k u) 1) (by positivity) p.ne') ?_
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by simp; positivity) l
  rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
  exact lt_of_le_of_lt (rpow_le_rpow (by positivity)
    (add_le_add_right (one_div_le_one_div_of_le q l) 1) k.le)
    (rpow_lt_rpow_of_exponent_lt (by simp; positivity) u)

-- 154:9-155:114 example TwoSidedEuler | Substitute u = −x − 1 on the negative tail, then join the two ends.
theorem example_3_2_20 : Tendsto (fun x : ℝ => (1+1/x)^x) infinityBase (𝓝 (exp 1)) := by
  obtain ⟨s,t,h⟩ := p154_l31
  have p : Tendsto (fun x : ℝ => (1+1/x)^x) atTop (𝓝 (exp 1)) :=
    theorem_3_2_3_b s t ((eventually_ge_atTop 1).mono fun x k => (h x k).1.le)
      ((eventually_ge_atTop 1).mono fun x k => (h x k).2.le)
  apply p.sup
  have v : Tendsto (fun x : ℝ => -x-1) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atBot (-1:ℝ) tendsto_neg_atBot_atTop
  have w : Tendsto (fun x : ℝ => 1+1/(-x-1)) atBot (𝓝 1) := by
    simpa [one_div] using v.inv_tendsto_atTop.const_add (1:ℝ)
  have r := (p.comp v).mul w
  rw [mul_one] at r
  apply r.congr'
  filter_upwards [eventually_lt_atBot (-1:ℝ)] with x k
  have a : 0 < -x-1 := by linarith
  have b : 0 < 1+1/(-x-1) := by positivity
  have c : x ≠ 0 := by linarith
  have d : 1+1/x = (1+1/(-x-1))⁻¹ := by
    field_simp [a.ne',b.ne']; ring
  simp only [Function.comp_apply,d,Real.inv_rpow b.le,← Real.rpow_neg b.le]
  exact (by simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add b (-x-1) 1).symm)

-- 155:115-120 example EulerNearZero | Inversion sends both sides of the puncture to unsigned infinity.
theorem example_3_2_21 : Tendsto (fun t : ℝ => (1+t)^(1/t)) (𝓝[≠] 0) (𝓝 (exp 1)) := by
  simpa [Function.comp_def,one_div] using example_3_2_20.comp reciprocalFar

-- 155:121-156:15 example ExponentialBeatsLinear | The exponential dominates the identity for every base above one.
theorem example_3_2_22 {q : ℝ} (k : 1 < q) :
    Tendsto (fun x : ℝ => x/q^x) atTop (𝓝 0) := by
  have p : 0 < q := by linarith
  simpa [Real.rpow_def_of_pos p] using
    (isLittleO_pow_exp_pos_mul_atTop 1 (log_pos k)).tendsto_div_nhds_zero

-- 156:16-47 example LinearBeatsLogarithm | Both increasing and decreasing logarithms are sublinear.
theorem example_3_2_23 {a : ℝ} (_p : 0 < a) (_k : a ≠ 1) :
    Tendsto (fun x : ℝ => logb a x/x) atTop (𝓝 0) :=
  (Real.isLittleO_logb_id_atTop (b := a)).tendsto_div_nhds_zero

-- 156:51-157:10 definition MonotoneFunction | The four order predicates, with equality cases restored for weak comparisons.
theorem definition_3_2_17 (f : ℝ → ℝ) (E : Set ℝ) :
    (StrictMonoOn f E ↔ ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x < y → f x < f y) ∧
    (MonotoneOn f E ↔ ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x < y → f x ≤ f y) ∧
    (AntitoneOn f E ↔ ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x < y → f y ≤ f x) ∧
    (StrictAntiOn f E ↔ ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x < y → f y < f x) := by
  refine ⟨Iff.rfl,⟨fun h _ i _ j k => h i j k.le,?_⟩,⟨fun h _ i _ j k => h i j k.le,?_⟩,Iff.rfl⟩
  all_goals
    intro h x i y j u
    rcases u.eq_or_lt with rfl|k
    · exact le_rfl
    exact h i j k

variable {L : Filter ℝ} {E : Set ℝ} {f : ℝ → ℝ}

-- 157:14-33 theorem MonotoneUpperEnd | A cofinal filter on the deleted domain has limit exactly its image supremum.
theorem theorem_3_2_6_upper [L.NeBot] (t : E ∈ L) (p : ∀ x ∈ E, ∀ᶠ y in L, x ≤ y)
    (m : MonotoneOn f E) :
    ((∃ A, Tendsto f L (𝓝 A)) ↔ BddAbove (f '' E)) ∧
    (BddAbove (f '' E) → Tendsto f L (𝓝 (sSup (f '' E)))) := by
  have r (k : BddAbove (f '' E)) : Tendsto f L (𝓝 (sSup (f '' E))) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨_,⟨x,i,rfl⟩,u⟩ := exists_lt_of_lt_csSup ((Filter.nonempty_of_mem t).image f) ha
      filter_upwards [t,p x i] with y j w
      exact u.trans_le (m i j w)
    intro b hb
    exact (show ∀ᶠ y in L, y ∈ E from t).mono fun _ j =>
      (le_csSup k (mem_image_of_mem f j)).trans_lt hb
  refine ⟨⟨?_,fun k => ⟨_,r k⟩⟩,r⟩
  rintro ⟨A,u⟩
  refine ⟨A,?_⟩
  rintro _ ⟨x,i,rfl⟩
  exact ge_of_tendsto u (by filter_upwards [t,p x i] with y j w; exact m i j w)

-- 157:33-35 theorem MonotoneLowerEnd | Coinitial version gives the image infimum.
theorem theorem_3_2_6_lower [L.NeBot] (t : E ∈ L) (p : ∀ x ∈ E, ∀ᶠ y in L, y ≤ x)
    (m : MonotoneOn f E) :
    ((∃ A, Tendsto f L (𝓝 A)) ↔ BddBelow (f '' E)) ∧
    (BddBelow (f '' E) → Tendsto f L (𝓝 (sInf (f '' E)))) := by
  have r (k : BddBelow (f '' E)) : Tendsto f L (𝓝 (sInf (f '' E))) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [t] with y j
      exact ha.trans_le (csInf_le k (mem_image_of_mem f j))
    intro b hb
    obtain ⟨_,⟨x,i,rfl⟩,u⟩ := exists_lt_of_csInf_lt ((Filter.nonempty_of_mem t).image f) hb
    filter_upwards [t,p x i] with y j w
    exact (m j i w).trans_lt u
  refine ⟨⟨?_,fun k => ⟨_,r k⟩⟩,r⟩
  rintro ⟨A,u⟩
  refine ⟨A,?_⟩
  rintro _ ⟨x,i,rfl⟩
  exact le_of_tendsto u (by filter_upwards [t,p x i] with y j w; exact m j i w)

-- 157:11-18 claim EndpointBases | Instantiate cofinality at finite and infinite endpoints.
theorem p157_l11 {a b : ℝ} (h : IsLUB E b) (k : IsGLB E a) :
    (∀ x ∈ E \ {b}, ∀ᶠ y in approach E b, x ≤ y) ∧
    (∀ x ∈ E \ {a}, ∀ᶠ y in approach E a, y ≤ x) ∧
    (∀ x ∈ E, ∀ᶠ y in atTop ⊓ 𝓟 E, x ≤ y) ∧ (∀ x ∈ E, ∀ᶠ y in atBot ⊓ 𝓟 E, y ≤ x) :=
  ⟨fun x i => (eventually_ge_nhds ((h.1 i.1).lt_of_ne i.2)).filter_mono nhdsWithin_le_nhds,
    fun x i => (eventually_le_nhds ((k.1 i.1).lt_of_ne (Ne.symm i.2))).filter_mono nhdsWithin_le_nhds,
    fun x _ => (eventually_ge_atTop x).filter_mono inf_le_left,
    fun x _ => (eventually_le_atBot x).filter_mono inf_le_left⟩

-- 157:22-23 counterexample EndpointJump | At an included endpoint a monotone jump can exceed the punctured limit.
theorem p157_l22_obstruction : ∃ g : ℝ → ℝ, MonotoneOn g (Iic 0) ∧
    Tendsto g (approach (Iic 0) 0) (𝓝 0) ∧ 0 < g 0 := by
  refine ⟨fun x => if x < 0 then 0 else 1,?_,?_,by simp⟩
  · intro x _ y _ h; dsimp only; split_ifs <;> linarith
  apply theorem_3_2_1_a
  filter_upwards [self_mem_nhdsWithin] with x i
  exact if_pos (lt_of_le_of_ne i.1 i.2)

-- 157:22-33 correction DeletedEndpointBound | Restore the one deleted value with a maximum when bounding the entire domain.
theorem p157_l22_corrected (b : ℝ) : BddAbove (f '' E) ↔ BddAbove (f '' (E \ {b})) := by
  refine ⟨fun h => h.mono (image_mono sdiff_subset),?_⟩
  rintro ⟨M,h⟩
  refine ⟨max M (f b),?_⟩
  rintro _ ⟨x,i,rfl⟩
  by_cases e : x = b
  · subst x; exact le_max_right _ _
  exact le_max_of_le_left (h ⟨x,⟨i,e⟩,rfl⟩)

-- 157:11-35 claim FiniteEndpointCriteria | Delete each endpoint for its limit, but bound the entire image in both criteria.
theorem p157_l14 {a b : ℝ} (lo : IsGLB E a) (hi : IsLUB E b)
    (u : accum E a) (v : accum E b) (m : MonotoneOn f E) :
    ((∃ A, Tendsto f (approach E b) (𝓝 A)) ↔ BddAbove (f '' E)) ∧
    ((∃ A, Tendsto f (approach E a) (𝓝 A)) ↔ BddBelow (f '' E)) := by
  haveI : (approach E a).NeBot := u
  haveI : (approach E b).NeBot := v
  have k := p157_l11 hi lo
  refine ⟨(theorem_3_2_6_upper self_mem_nhdsWithin k.1
    (m.mono sdiff_subset)).1.trans (p157_l22_corrected b).symm,
    (theorem_3_2_6_lower self_mem_nhdsWithin k.2.1 (m.mono sdiff_subset)).1.trans ?_⟩
  refine ⟨?_,fun h => h.mono (image_mono sdiff_subset)⟩
  rintro ⟨M,h⟩
  refine ⟨min M (f a),?_⟩
  rintro _ ⟨x,i,rfl⟩
  by_cases e : x = a
  · subst x; exact min_le_right _ _
  exact le_trans (min_le_left _ _) (h ⟨x,⟨i,e⟩,rfl⟩)

abbrev FiniteEndpointCriteria := @p157_l14

abbrev PositiveFloorFailure := @p154_l18_obstruction
abbrev PositiveFloorEventually := @p154_l18_corrected
abbrev EulerFloorComparison := @p154_l31
abbrev TwoSidedEuler := @example_3_2_20
abbrev EulerNearZero := @example_3_2_21
abbrev ExponentialBeatsLinear := @example_3_2_22
abbrev LinearBeatsLogarithm := @example_3_2_23
abbrev MonotoneFunction := @definition_3_2_17
abbrev MonotoneUpperEnd := @theorem_3_2_6_upper
abbrev MonotoneLowerEnd := @theorem_3_2_6_lower
abbrev EndpointBases := @p157_l11
abbrev EndpointJump := @p157_l22_obstruction
abbrev DeletedEndpointBound := @p157_l22_corrected

end
end Zorich.MathematicalAnalysis1.Chapter03
