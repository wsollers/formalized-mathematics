import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dimensions
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Puncture
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Plane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The planar Bergman dimension dichotomy

Lebl cites Wiegerinck on p. 161 and does not give a proof. Here is a
supplied argument. Fix a square-integrable holomorphic f with f(p) ≠ 0.

* If the complement has positive area, a bounded Cauchy transform there
  has nonzero derivative at p. Its powers times f are independent.
* If the complement has area zero, use divided differences of f, with
  a correction for the 1/z term at infinity. A linear dependence would
  express f as a quotient of polynomials. The quotient is L² off its
  poles on the entire plane, so it extends to an entire Bergman function.
  This uses Exercises 5.2.3(b) and 5.2.2(a), both proved independently
  below the claim in the source order. We use only linearity of the
  point evaluation from p. 162.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Planar
open Chapter01 Chapter04 Complex Function Filter MeasureTheory Set Metric
open scoped ENNReal Topology
variable {U : Set (Space 1)}

def coord (z : ℂ) : Space 1 := fun _ => z

lemma coord_apply (x : Space 1) : coord (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]; rfl

-- Choose the numerator so the derivative at a is exactly the area of E.
-- Integrating 1/|w - z| inside the unit disc and using 1 elsewhere gives
-- a uniform bound, even for points arbitrarily close to E.
lemma multiplier {E : Set ℂ} (m : MeasurableSet E) (b : Bornology.IsBounded E)
    (pos : volume E ≠ 0) (o : IsOpen U) (outside : ∀ w ∈ E, coord w ∉ U)
    (a : ℂ) (ha : coord a ∈ U) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (coord ⁻¹' U) ∧
      (∃ C, ∀ z, ‖h z‖ ≤ C) ∧ deriv h a ≠ 0 := by
  let g (w : ℂ) := (w - a)^2
  let h (z : ℂ) := ∫ w in E, g w / (w - z)
  let D (z w : ℂ) := g w / (w - z)^2
  obtain ⟨M, bound⟩ := b.isCompact_closure.exists_bound_of_continuousOn
    (show Continuous g by unfold g; fun_prop).continuousOn
  have measurableNumerator : Measurable g := by unfold g; measurability
  have fin : volume E < ∞ :=
    (measure_mono subset_closure).trans_lt b.isCompact_closure.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using fin⟩
  have onE (w) (hw : w ∈ E) : ‖g w‖ ≤ M := bound w (subset_closure hw)
  let W := (ball (0 : ℂ) 1).indicator fun w => ‖w‖⁻¹
  have integrableBound (z : ℂ) : Integrable (fun w => (W (w - z) + 1) * M) (volume.restrict E) :=
    (((inverse_weight 1).comp_sub_right z).integrableOn.add (integrable_const _)).mul_const _
  have domination (z : ℂ) : ∀ᵐ w ∂volume.restrict E, ‖g w / (w - z)‖ ≤ (W (w - z) + 1) * M := by
    filter_upwards [ae_restrict_mem m] with w hw
    rw [norm_div, div_eq_mul_inv, mul_comm]
    have le : ‖w - z‖⁻¹ ≤ W (w - z) + 1 := by
      by_cases t : w - z ∈ ball (0 : ℂ) 1
      · simp [W, t]
      simp only [W, indicator_of_notMem t, zero_add]
      exact inv_le_one_of_one_le₀ (not_lt.mp (mt mem_ball_zero_iff.mpr t))
    exact mul_le_mul le (onE w hw) (norm_nonneg _) ((inv_nonneg.mpr (norm_nonneg _)).trans le)
  have integrableKernel (z : ℂ) : IntegrableOn (fun w => g w / (w - z)) E :=
    (integrableBound z).mono'
      (measurableNumerator.div (by measurability)).aestronglyMeasurable (domination z)
  have transformDerivative (z : ℂ) (hz : coord z ∈ U) : HasDerivAt h (∫ w in E, D z w) z := by
    obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.mp ((o.preimage
      (show Continuous coord by unfold coord; fun_prop)).mem_nhds (show z ∈ coord ⁻¹' U from hz))
    have separation {w x} (hw : w ∈ E) (hx : x ∈ ball z (r/2)) : r/2 ≤ ‖w - x‖ := by
      rw [← dist_eq_norm_sub]
      have q : r ≤ dist w z := not_lt.mp (fun e => outside w hw (s (mem_ball.mpr e)))
      linarith [mem_ball.mp hx, dist_triangle w x z]
    have derivativeBound : ∀ᵐ w ∂volume.restrict E, ∀ x ∈ ball z (r/2), ‖D x w‖ ≤ M / (r/2)^2 := by
      filter_upwards [ae_restrict_mem m] with w hw
      intro x hx
      unfold D; rw [norm_div, norm_pow (w - x)]
      gcongr
      · exact (norm_nonneg _).trans (onE w hw)
      · exact onE w hw
      · exact separation hw hx
    have kernelDerivative : ∀ᵐ w ∂volume.restrict E, ∀ x ∈ ball z (r/2),
        HasDerivAt (fun y => g w / (w-y)) (D x w) x := by
      filter_upwards [ae_restrict_mem m] with w hw
      intro x hx
      have l := norm_pos_iff.mp ((half_pos p).trans_le (separation hw hx))
      simpa [D] using (hasDerivAt_const x (g w)).fun_div
        ((hasDerivAt_const x w).sub (hasDerivAt_id' x)) l
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x w => g w / (w - x)) (F' := D) (ball_mem_nhds z (half_pos p))
      (Eventually.of_forall fun x => (integrableKernel x).aestronglyMeasurable)
      (integrableKernel z) (measurableNumerator.div (by measurability)).aestronglyMeasurable
      derivativeBound (integrable_const _) kernelDerivative).2
  refine ⟨h, fun z hz => (transformDerivative z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · refine ⟨((∫ w, W w) + volume.real E) * M, fun z => ?_⟩
    apply (norm_integral_le_of_norm_le (integrableBound z) (domination z)).trans
    rw [integral_mul_const, integral_add ((inverse_weight 1).comp_sub_right z).integrableOn
      (integrable_const _), setIntegral_const, smul_eq_mul, mul_one]
    have nonneg : ∀ w, 0 ≤ W (w - z) := fun w => indicator_nonneg (fun _ _ => by positivity) _
    have le := setIntegral_le_integral (s := E) ((inverse_weight 1).comp_sub_right z)
      (Eventually.of_forall nonneg)
    conv_rhs at le => rw [integral_sub_right_eq_self]
    obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero pos
    exact mul_le_mul_of_nonneg_right (add_le_add_left le _) ((norm_nonneg _).trans (onE w hw))
  rw [(transformDerivative a ha).deriv, setIntegral_congr_fun m (g := fun _ => 1) (by
    intro w hw
    have ne : w ≠ a := fun h => outside w hw (h.symm ▸ ha)
    exact div_self (pow_ne_zero _ (sub_ne_zero.mpr ne))), setIntegral_const]
  simpa [Measure.real] using (ENNReal.toReal_pos pos fin.ne).ne'

-- The multiplier maps a neighborhood where f is nonzero onto a
-- neighborhood of its value. A polynomial vanishing there is zero.
lemma positive_complement (o : IsOpen U) (pos : volume (coord ⁻¹' U)ᶜ ≠ 0)
    (F : A U) (p : Space 1) (hp : p ∈ U) (ne : rep F p ≠ 0) : ¬ Module.Finite ℂ (A U) := by
  let V := coord ⁻¹' U
  have openPreimage : IsOpen V := o.preimage (show Continuous coord by unfold coord; fun_prop)
  obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (s := fun k : ℕ => Vᶜ ∩ ball (0 : ℂ) k)
    (by rw [← inter_iUnion, iUnion_ball_nat, inter_univ]; exact pos)
  have a : coord (p 0) ∈ U := by rw [coord_apply]; exact hp
  obtain ⟨h, d, ⟨C, b⟩, nonzeroDerivative⟩ := multiplier
    (openPreimage.measurableSet.compl.inter measurableSet_ball)
    (isBounded_ball.subset inter_subset_right) hk.ne' o (fun _ hw => hw.1) _ a
  let t (x : Space 1) := h (x 0)
  have multiplierHolomorphic : DifferentiableOn ℂ t U :=
    d.comp (differentiable_apply 0).differentiableOn (fun x hx => by
      change coord (x 0) ∈ U; rwa [coord_apply])
  let D := U ∩ (rep F ⁻¹' {0}ᶜ)
  have infiniteImage : (t '' D).Infinite := by
    apply infinite_of_mem_nhds (h (p 0))
    rw [← (d.analyticAt (openPreimage.mem_nhds a)).hasStrictDerivAt.map_nhds_eq nonzeroDerivative]
    have m := ((rep_diff F).differentiableAt (o.mem_nhds hp)).continuousAt
    have nonzeroNeighborhood : D ∈ 𝓝 p := inter_mem (o.mem_nhds hp)
      (m.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds ne))
    have c : ContinuousAt coord (p 0) := by unfold coord; fun_prop
    have e := c.preimage_mem_nhds (show D ∈ 𝓝 (coord (p 0)) by rwa [coord_apply])
    rw [Filter.mem_map]
    filter_upwards [e] with z hz
    exact ⟨coord z, hz, rfl⟩
  have powersHolomorphic (j : ℕ) := (rep_diff F).mul (multiplierHolomorphic.pow j)
  have m (j : ℕ) : MemLp (fun x => rep F x * (t x)^j) 2 (bulk U) := by
    refine ((Lp.memLp F.val).ae_eq (rep_ae F).symm).of_le_mul (c := C^j)
      ((powersHolomorphic j).continuousOn.aestronglyMeasurable o.measurableSet) ?_
    apply Eventually.of_forall
    intro x
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b _) _) (norm_nonneg _)
  let v (j : ℕ) := embed (powersHolomorphic j) (m j)
  intro fin
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  apply power_independent v infiniteImage (w := rep F) (fun _ hx => hx.2)
  intro x hx
  exact ⟨(p162_l03 o hx.1).toLinearMap, fun j => rep_embed o _ _ hx.1⟩

lemma coord_norm (x : Space 1) : ‖x‖ = ‖x 0‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => by rw [Subsingleton.elim i 0])) (norm_le_pi_norm _ _)

lemma decay : MemLp (fun x : Space 1 => ((1 + ‖x‖)^2)⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  have k : Integrable (fun x : Space 1 => (1 + ‖x‖)^(-(4 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num [Space, p013_l04, Module.finrank_pi_fintype])
  convert! k using 1
  funext x
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖),
    Real.rpow_ofNat, inv_pow, ← pow_mul]

-- At the center use the derivative, so the difference quotient remains
-- holomorphic on all of U.
def divide (f : Space 1 → ℂ) (p x : Space 1) := dslope (f ∘ coord) (p 0) (x 0)

lemma divide_holomorphic (o : IsOpen U) (F : A U) {p : Space 1} (hp : p ∈ U) :
    DifferentiableOn ℂ (divide (rep F) p) U := by
  have d : Differentiable ℂ coord := by unfold coord; fun_prop
  have a := (rep_diff F).comp d.differentiableOn (mapsTo_preimage _ _)
  have s := (Complex.differentiableOn_dslope ((o.preimage d.continuous).mem_nhds
    (show p 0 ∈ coord ⁻¹' U by change coord _ ∈ U; rwa [coord_apply]))).mpr a
  exact s.comp (differentiable_apply 0).differentiableOn (fun x hx => by
    change coord (x 0) ∈ U; rwa [coord_apply])

lemma divide_eq (f : Space 1 → ℂ) (p x : Space 1) :
    (x 0 - p 0) * divide f p x = f x - f p := by
  simpa [smul_eq_mul, divide, coord_apply] using sub_smul_dslope (f ∘ coord) (p 0) (x 0)

lemma pole_bound {x p : Space 1} {r : ℝ} (hr : 0 < r) (out : x ∉ closedBall p r) :
    ‖(x 0 - p 0)⁻¹‖ ≤ (1 + (1 + ‖p‖) / r) / (1 + ‖x‖) := by
  have lt : r < ‖x 0 - p 0‖ := by
    have := lt_of_not_ge (mt mem_closedBall.mpr out)
    rwa [dist_eq_norm_sub, coord_norm (x-p), Pi.sub_apply] at this
  rw [norm_inv, inv_le_iff_one_le_mul₀ (hr.trans lt), mul_comm, ← mul_div_assoc,
    le_div_iff₀ (by positivity), one_mul, mul_add, mul_one, ← mul_div_assoc]
  have a : 1 + ‖p‖ ≤ ‖x 0 - p 0‖ * (1 + ‖p‖) / r := by
    rw [le_div_iff₀ hr, mul_comm]
    gcongr
  rw [coord_norm x]
  rw [coord_norm p] at a ⊢
  linarith [norm_sub_norm_le (x 0) (p 0)]

-- Neither divided difference need be in L² at infinity individually.
-- Subtract the multiple that cancels the first-order term.
def difference (f : Space 1 → ℂ) (a p x : Space 1) :=
  divide f a x - (f a / f p) * divide f p x

lemma integrable_difference (o : IsOpen U) (F : A U) {p a : Space 1} (hp : p ∈ U)
    (ha : a ∈ U) (ne : rep F p ≠ 0) :
    MemLp (difference (rep F) a p) 2 (bulk U) := by
  let f := rep F
  let c := f a / f p
  let g := difference f a p
  have d : DifferentiableOn ℂ g U :=
    (divide_holomorphic o F ha).sub ((divide_holomorphic o F hp).const_mul c)
  obtain ⟨r, hr, discA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  obtain ⟨s, hs, discP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  let K := closedBall a r ∪ closedBall p s
  have sub : K ⊆ U := union_subset discA discP
  have k : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  -- Use continuity on two compact discs about the removable poles.
  have inside : IntegrableOn (fun x => ‖g x‖^2) K :=
    ((d.continuousOn.mono sub).norm.pow 2).integrableOn_compact k
  let B := 1 + (1 + ‖a‖) / r
  let C := 1 + (1 + ‖p‖) / s
  let M := B + ‖c‖ * C
  let N := ‖f a * (p 0 - a 0)‖ * B * C
  have integrableOutside : MemLp g 2 (bulk (U \ K)) := by
    have base := ((Lp.memLp F.val).ae_eq (rep_ae F).symm).norm.const_mul M
    have bound := base.add ((decay.restrict U).const_mul N)
    refine (bound.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).mono
      ((d.continuousOn.mono sdiff_subset).aestronglyMeasurable
        (o.measurableSet.diff k.measurableSet)) ?_
    filter_upwards [ae_restrict_mem (o.measurableSet.diff k.measurableSet)] with x hx
    have boundAtA := pole_bound hr (fun h => hx.2 (Or.inl h))
    have boundAtP := pole_bound hs (fun h => hx.2 (Or.inr h))
    have neq {y : Space 1} {t : ℝ} (ht : 0 < t) (out : x ∉ closedBall y t) : x 0 - y 0 ≠ 0 := by
      intro h
      apply out
      rw [show x = y by rw [← coord_apply x, ← coord_apply y, sub_eq_zero.mp h]]
      exact mem_closedBall_self ht.le
    have notA := neq hr (fun h => hx.2 (Or.inl h))
    have notP := neq hs (fun h => hx.2 (Or.inr h))
    have quotientA : divide f a x = (f x - f a) / (x 0 - a 0) :=
      (eq_div_iff notA).mpr ((mul_comm ..).trans (divide_eq _ _ _))
    have quotientP : divide f p x = (f x - f p) / (x 0 - p 0) :=
      (eq_div_iff notP).mpr ((mul_comm ..).trans (divide_eq _ _ _))
    -- Away from the discs the first summand is bounded by M|f(x)|
    -- and the second by N/(1 + ‖x‖)².
    have eq : g x = ((x 0 - a 0)⁻¹ - c * (x 0 - p 0)⁻¹) * f x +
        f a * (p 0 - a 0) * (x 0 - a 0)⁻¹ * (x 0 - p 0)⁻¹ := by
      unfold g difference c
      rw [quotientA, quotientP]
      change f p ≠ 0 at ne
      field_simp
      ring
    rw [eq]
    apply (norm_add_le _ _).trans
    apply le_trans _ (le_abs_self _)
    change _ ≤ M * ‖f x‖ + N * ((1 + ‖x‖)^2)⁻¹
    simp only [norm_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (boundAtA.trans (div_le_self (by positivity) (by simp)))
        (mul_le_mul_of_nonneg_left (boundAtP.trans (div_le_self (by positivity) (by simp)))
          (norm_nonneg _))
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left boundAtA
      (mul_nonneg (norm_nonneg (f a)) (norm_nonneg (p 0 - a 0)))) boundAtP
      (norm_nonneg _) (by positivity))
    unfold N B C
    rw [norm_mul, ← inv_pow]
    exact le_of_eq (by ring)
  apply (memLp_two_iff_integrable_sq_norm (d.continuousOn.aestronglyMeasurable o.measurableSet)).mpr
  have outside := (memLp_two_iff_integrable_sq_norm
    integrableOutside.aestronglyMeasurable).mp integrableOutside
  exact (inside.union outside).mono_set (fun x h => or_iff_not_imp_left.mpr (fun hx => ⟨h, hx⟩))

-- On the entire plane off {Q = 0}, the fraction agrees a.e. with f.
-- Its norm survives extension, whereas every entire L² function vanishes.
lemma no_fraction (full : volume (coord ⁻¹' U)ᶜ = 0)
    (F : A U) {p : Space 1} (hp : p ∈ U) (ne : rep F p ≠ 0)
    {P Q : Space 1 → ℂ} (dP : Differentiable ℂ P) (dQ : Differentiable ℂ Q)
    (den : Q p ≠ 0) (eq : ∀ x ∈ U, Q x * rep F x = P x) : False := by
  have ae : ∀ᵐ x ∂(volume : Measure (Space 1)), x ∈ U := by
    let T := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ)
    have mp : MeasurePreserving T volume volume := volume_preserving_piUnique (fun _ : Fin 1 => ℂ)
    have good : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ coord ⁻¹' U := ae_iff.mpr full
    filter_upwards [mp.quasiMeasurePreserving.ae good] with x hx
    change coord (x 0) ∈ U at hx
    rwa [coord_apply] at hx
  have mem : MemLp (rep F) 2 volume := by
    have m := (Lp.memLp F.val).ae_eq (rep_ae F).symm
    rwa [bulk, Measure.restrict_eq_self_of_ae_mem ae] at m
  let D := regularSet univ Q
  have domain : Chapter00.p006_l08 (univ : Set (Space 1)) := ⟨isOpen_univ, isConnected_univ⟩
  have hol := of_joint isOpen_univ dQ.differentiableOn
  have nz : ¬ EqOn Q 0 univ := fun e => den (e (mem_univ p))
  have op : IsOpen D := (p041_l37 domain hol nz).1
  have d : DifferentiableOn ℂ (fun x => P x / Q x) D := by
    simp only [div_eq_mul_inv]
    exact dP.differentiableOn.mul (dQ.differentiableOn.inv (fun _ h => h.2))
  have matchVal (x) (hx : x ∈ U) (h : x ∈ D) : P x / Q x = rep F x :=
    (div_eq_iff (show Q x ≠ 0 from h.2)).mpr ((eq _ hx).symm.trans (mul_comm ..))
  have m : MemLp (fun x => P x / Q x) 2 (bulk D) := by
    apply (mem.restrict D).ae_eq
    filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem op.measurableSet] with x hx h
    exact (matchVal _ hx h).symm
  obtain ⟨G, _, norm⟩ := exercise_5_2_3_b domain hol nz (embed d m)
  letI := exercise_5_2_2_a (n := 1)
  have zero : embed d m = 0 := norm_eq_zero.mp (by rw [← norm, Subsingleton.elim G 0, norm_zero])
  have h : p ∈ D := ⟨mem_univ _, den⟩
  have ev : (p162_l03 op h) (embed d m) = rep F p :=
    (rep_embed op d m h).trans (matchVal _ hp h)
  exact ne (ev.symm.trans (by rw [zero, map_zero]))

lemma null_complement (o : IsOpen U) (full : volume (coord ⁻¹' U)ᶜ = 0)
    (F : A U) (p : Space 1) (hp : p ∈ U) (ne : rep F p ≠ 0) : ¬ Module.Finite ℂ (A U) := by
  classical
  let f := rep F
  let D := U ∩ (f ⁻¹' {0}ᶜ)
  have inf : D.Infinite := infinite_of_mem_nhds p (inter_mem (o.mem_nhds hp)
    (((rep_diff F).differentiableAt (o.mem_nhds hp)).continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds ne)))
  letI : Infinite D := infinite_coe_iff.mpr inf
  have d (a : D) : DifferentiableOn ℂ (difference f a p) U :=
    (divide_holomorphic o F a.property.1).sub ((divide_holomorphic o F hp).const_mul (f a / f p))
  -- Record the correction as an extra scalar coordinate so that a
  -- dependence gives a relation among the original divided differences.
  let v (a : D) : A U × ℂ :=
    (embed (d a) (integrable_difference o F hp a.property.1 ne), f a / f p)
  intro fin
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  apply linearIndependent_iff'.mpr
  intro s c h a ha
  by_contra nonzeroCoefficient
  have relation (x : Space 1) (hx : x ∈ U) : ∑ b ∈ s, c b * divide f b x = 0 := by
    let L := (p162_l03 o hx).toLinearMap.comp (LinearMap.fst ℂ (A U) ℂ) +
      divide f p x • LinearMap.snd ℂ (A U) ℂ
    have val (b : D) : L (v b) = divide f b x := by
      change rep (v b).1 x + divide f p x * (v b).2 = _
      unfold v
      dsimp only
      rw [rep_embed o _ _ hx]
      unfold difference
      ring
    have e := congrArg L h
    simpa only [map_sum, map_smul, val, smul_eq_mul, map_zero] using e
  -- Clear all denominators at once. At a only the term indexed by a
  -- survives in Q, and its coefficient is nonzero.
  let factors (b : D) (x : Space 1) := ∏ i ∈ s.erase b, (x 0 - i.val 0)
  let Q (x : Space 1) := ∑ b ∈ s, c b * factors b x
  let P (x : Space 1) := ∑ b ∈ s, c b * factors b x * f b
  have regularFactors (b : D) : Differentiable ℂ (factors b) := by
    unfold factors
    induction s.erase b using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((differentiable_apply 0).sub_const (i.val 0)).mul ih
  have dP : Differentiable ℂ P := by unfold P; fun_prop
  have dQ : Differentiable ℂ Q := by unfold Q; fun_prop
  have nonzeroDenominator : Q a ≠ 0 := by
    unfold Q
    rw [Finset.sum_eq_single_of_mem a ha]
    · apply mul_ne_zero nonzeroCoefficient
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      have differentIndex := (Finset.mem_erase.mp hb).1
      apply sub_ne_zero.mpr
      intro eq
      apply differentIndex
      apply Subtype.ext
      rw [← coord_apply b.val, ← coord_apply a.val, eq]
    intro b hb diff
    unfold factors
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨diff.symm, ha⟩)
      (by simp), mul_zero]
  apply no_fraction full F a.property.1 a.property.2 dP dQ nonzeroDenominator
  intro x hx
  have e := congrArg (fun z => z * (∏ i ∈ s, (x 0 - i.val 0))) (relation _ hx)
  rw [zero_mul, Finset.sum_mul] at e
  apply sub_eq_zero.mp
  unfold Q P
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← e]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [← Finset.mul_prod_erase s (fun i => x 0 - i.val 0) hb]
  change c b * factors b x * f x - c b * factors b x * f b =
    c b * divide f b x * ((x 0 - b.val 0) * factors b x)
  linear_combination -(c b * factors b x) * divide_eq f b x

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Planar

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Set Planar

/-- Lebl, p. 161, lines 61–62. The Bergman space of a plane domain
is either trivial or infinite-dimensional. -/
theorem p161_l61 {U : Set (Space 1)} (domain : Chapter00.p006_l08 U) :
    Subsingleton (A U) ∨ ¬ Module.Finite ℂ (A U) := by
  by_cases h : ∀ F : A U, ∀ p ∈ U, rep F p = 0
  · left
    constructor
    intro F G
    apply Subtype.ext
    refine Lp.ext ((rep_ae F).symm.trans (Filter.EventuallyEq.trans ?_ (rep_ae G)))
    filter_upwards [ae_restrict_mem domain.1.measurableSet] with x hx
    rw [h F x hx, h G x hx]
  right
  push Not at h
  obtain ⟨F, p, hp, ne⟩ := h
  by_cases full : volume (coord ⁻¹' U)ᶜ = 0
  · exact Planar.null_complement domain.1 full F p hp ne
  exact Planar.positive_complement domain.1 full F p hp ne

abbrev PlanarBergmanDichotomy := @p161_l61
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
