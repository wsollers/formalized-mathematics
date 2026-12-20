import Trench.IntroductionToRealAnalysis.Chapter05.Radial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
variable {n : ℕ}

def weight (a : Fin n → ℝ) (b : ℝ) (x : E n) :=
  (∏ i, |x i| ^ a i) / ‖x‖ ^ b

def extendedAtZero (f : E n → ℝ) :=
  (∃ L, Tendsto f (𝓝[≠] 0) (𝓝 L)) ∨ Tendsto f (𝓝[≠] 0) atTop ∨ Tendsto f (𝓝[≠] 0) atBot

private theorem radialApproach {u : E n} (h : u ≠ 0) :
    Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((show Continuous (fun t : ℝ => t • u) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht => smul_ne_zero (show 0 < t from ht).ne' h

theorem exercise_5_2_7_corrected [NeZero n] (a : Fin n → ℝ) (b : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : 0 ≤ b) :
    (b < ∑ i, a i → Tendsto (weight a b) (𝓝[≠] 0) (𝓝 0)) ∧
    (a = 0 → b = 0 → ∀ x, weight a b x = 1) ∧
    (a = 0 → 0 < b → Tendsto (weight a b) (𝓝[≠] 0) atTop) ∧
    (2 ≤ n → a ≠ 0 → ∑ i, a i ≤ b → ¬extendedAtZero (weight a b)) ∧
    (n = 1 → ∀ x : E n, x ≠ 0 → weight a b x = ‖x‖ ^ ((∑ i, a i)-b)) := by
  refine ⟨fun h => ?_,fun h k x => by simp [weight,h,k],fun h k => ?_,fun m h k => ?_,
    fun m x hx => ?_⟩
  · have u := sub_pos.mpr h
    have v : Tendsto (fun x : E n => ‖x‖ ^ ((∑ i, a i)-b)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow u.ne'] using
        ((continuous_norm.rpow_const (fun _ => Or.inr u.le)).tendsto (0:E n)).mono_left
          (nhdsWithin_le_nhds (s := {(0:E n)}ᶜ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    · exact Eventually.of_forall fun x => by unfold weight; positivity
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have p := norm_pos_iff.mpr (show x ≠ 0 from hx)
      rw [rpow_sub p,rpow_sum_of_pos p]
      exact div_le_div_of_nonneg_right (Finset.prod_le_prod
        (fun _ _ => by positivity) (fun i _ => rpow_le_rpow (abs_nonneg _) (boundCoord x i) (ha i)))
        (by positivity)
  · unfold weight
    simpa [h,Real.rpow_neg (norm_nonneg _),Function.comp_def] using
      (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos k)).comp (normRight (n := n))
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp h
    let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ji : i ≠ j := by
      unfold j
      split <;> intro e <;> have w := congrArg Fin.val e
      · change i.val = 1 at w; omega
      · change i.val = 0 at w; contradiction
    let u : E n := EuclideanSpace.single j 1
    have hu : u ≠ 0 := by intro w; have := congrArg (fun z : E n => z j) w; simp [u] at this
    have e (t : ℝ) : weight a b (t • u) = 0 := by
      unfold weight
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp [u,EuclideanSpace.single_apply,ji,Real.zero_rpow hi]),zero_div]
    let v : E n := WithLp.toLp 2 (fun _ => 1)
    have hv : v ≠ 0 := by intro w; have := congrArg (fun z : E n => z i) w; simp [v] at this
    have p : 0 < ‖v‖^b := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) _
    have low (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 1/‖v‖^b ≤ weight a b (t • v) := by
      rw [weight,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_rpow ht.le (norm_nonneg _)]
      simp only [PiLp.smul_apply,smul_eq_mul,show ∀ i, v i = 1 from fun _ => rfl,
        mul_one,abs_of_pos ht,← rpow_sum_of_pos ht,div_mul_eq_div_div]
      apply div_le_div_of_nonneg_right _ p.le
      exact (one_le_div (Real.rpow_pos_of_pos ht _)).mpr (Real.rpow_le_rpow_of_exponent_ge ht ht' k)
    rintro (⟨L,t⟩|t|t)
    · have g : L = 0 := tendsto_nhds_unique (t.comp (radialApproach hu))
        (tendsto_const_nhds.congr' (Eventually.of_forall fun s => (e s).symm))
      subst L
      have lt : ∀ᶠ z in 𝓝[>] (0:ℝ), z < 1 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
      have gt : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
      obtain ⟨z,zp,zq,zr⟩ := (gt.and (lt.and
        ((t.comp (radialApproach hv)).eventually (gt_mem_nhds (one_div_pos.mpr p))))).exists
      exact (low z zp zq.le).not_gt zr
    · obtain ⟨z,hz⟩ := ((t.comp (radialApproach hu)).eventually (eventually_gt_atTop 0)).exists
      simpa [Function.comp_def,e] using hz
    · obtain ⟨z,hz⟩ := ((t.comp (radialApproach hu)).eventually (eventually_lt_atBot 0)).exists
      simpa [Function.comp_def,e] using hz
  · subst n
    have p : ‖x‖ = |x 0| := lengthOfSquare (abs_nonneg _) (by simp [Fin.sum_univ_succ])
    rw [weight,rpow_sub (norm_pos_iff.mpr hx),p]; simp [Fin.sum_univ_succ]

theorem exercise_5_2_7 [NeZero n] (a : Fin n → ℝ) (b : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : 0 ≤ b) :
    extendedAtZero (weight a b) ↔ n = 1 ∨ a = 0 ∨ b < ∑ i, a i := by
  obtain ⟨small,constant,pole,none,one⟩ := exercise_5_2_7_corrected a b ha hb
  constructor
  · intro h
    by_contra! bad
    have := NeZero.ne n
    exact none (by omega) bad.2.1 bad.2.2 h
  rintro (dim|zero|pos)
  · rcases lt_trichotomy b (∑ i, a i) with l|e|g
    · exact .inl ⟨0,small l⟩
    · refine .inl ⟨1,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [one dim x hx,e,sub_self,Real.rpow_zero]
    · refine .inr (.inl (((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr g)).comp
        (normRight (n := n))).congr' ?_))
      filter_upwards [self_mem_nhdsWithin] with x hx using (one dim x hx).symm
  · rcases hb.eq_or_lt with e|h
    · exact .inl ⟨1,tendsto_const_nhds.congr' (Eventually.of_forall fun x =>
        (constant zero e.symm x).symm)⟩
    · exact .inr (.inl (pole zero h))
  · exact .inl ⟨0,small pos⟩

theorem answer_5_2_7_supplement [NeZero n] : Tendsto (weight (n := n) 0 0) (𝓝[≠] 0) (𝓝 1) := by
  unfold weight
  simp

theorem answer_5_2_7_counterexample :
    let a : Fin 1 → ℝ := fun _ => 1
    a ≠ 0 ∧ (∑ i, a i) = 1 ∧ Tendsto (weight a 1) (𝓝[≠] 0) (𝓝 1) := by
  intro a
  have e : (∑ i, a i) = 1 := by simp [a]
  refine ⟨fun h => by simpa [h] using e,e,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(exercise_5_2_7_corrected a 1 (fun _ => zero_le_one) zero_le_one).2.2.2.2 rfl x hx,e]
  simp

abbrev PowerProductThreshold := @exercise_5_2_7_corrected -- 326:15-21
abbrev ExtendedLimitClassificationInEveryPositiveDimension := @exercise_5_2_7 -- 326:15-21
abbrev ConstantProductAtZeroExponents := @answer_5_2_7_supplement -- 568:25-29
abbrev TheSingleCoordinateException := @answer_5_2_7_counterexample -- 568:25-29

end Trench.IntroductionToRealAnalysis.Chapter05
