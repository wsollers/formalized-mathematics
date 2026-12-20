import Trench.IntroductionToRealAnalysis.Chapter03.Oscillatory

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology

theorem exercise_3_4_19 {g d h : ℝ → ℝ} (G : DerivativesOn g d (Ici 0))
    (D : DerivativesOn d h (Ici 0)) (H : Absolute h 0 (Ici 0) atTop)
    (l : Tendsto d atTop (𝓝 0))
    (T : (∃ L, Tendsto g atTop (𝓝 L)) ∨ Tendsto g atTop atTop ∨ Tendsto g atTop atBot) :
    Conv (fun x => g x*sin x) 0 atTop ↔ Tendsto g atTop (𝓝 0) := by
  have C : ContinuousOn d (Ici 0) := fun _ hx => (D _ hx).continuousWithinAt
  obtain ⟨_,_,_,K⟩ := theorem_3_4_10 (infEnd 0) continuous_cos.continuousOn D H
    (M := 1) (fun x hx => by rw [example_3_4_5.2.1 x hx]; exact abs_sin_le_one x) l
  have W (x : ℝ) (hx : 0 ≤ x) : area (fun t => g t*sin t) 0 x =
      g 0-g x*cos x+area (fun t => cos t*d t) 0 x := by
    have E := C.mono (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self)
    have R := lemma_5_2_7 hx E
    have J := theorem_3_3_15 (fun t ht => (G t ht.1).mono Icc_subset_Ici_self)
      (G := fun t => -cos t) (g := sin)
      (fun t _ => by simpa using! (hasDerivAt_cos t).neg.hasDerivWithinAt (s := Icc 0 x))
      R (lemma_5_2_7 hx continuous_sin.continuousOn)
    simp only [neg_mul,cos_zero] at J
    rw [J,(exercise_5_2_1 ((lemma_5_2_7 hx continuous_cos.continuousOn).mul R)).2]; ring
  constructor
  · rintro ⟨L,w⟩
    have B := (K.const_add (g 0)).sub w
    have A : ∃ M, Tendsto (fun t => g t*cos t) atTop (𝓝 M) := by
      refine ⟨_,B.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; rw [W x hx]; ring
    obtain ⟨M,m⟩ := A
    have z : M = 0 := tendsto_nhds_unique (m.comp (Chapter02.phase (π/2)))
      (tendsto_const_nhds.congr (fun n => by simp [cos_add_nat_mul_two_pi]))
    subst M
    have R : Tendsto (fun n : ℕ => g (0+n*(2*π))) atTop (𝓝 0) :=
      (m.comp (Chapter02.phase 0)).congr fun n => by simp [cos_add_nat_mul_two_pi]
    rcases T with ⟨v,t⟩|t|t
    · rwa [← tendsto_nhds_unique (t.comp (Chapter02.phase 0)) R]
    · exact False.elim (not_tendsto_nhds_of_tendsto_atTop (t.comp (Chapter02.phase 0)) _ R)
    exact False.elim (not_tendsto_nhds_of_tendsto_atBot (t.comp (Chapter02.phase 0)) _ R)
  intro t
  refine ⟨_,(((Chapter02.damp t abs_cos_le_one).const_sub (g 0)).add K).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using (W x hx).symm
abbrev SineBoundaryTermDeterminesConvergence := @exercise_3_4_19 -- 178:56-61

theorem example_3_4_9 (p : ℝ) (e : 0 ≤ p) :
    let f := fun x : ℝ => (x-1)^p*(2+sin x)/(x-1/3)^(2*p)
    (∀ᶠ x in atTop, kernel p x/2 ≤ f x ∧ f x ≤ 4*kernel p x) ∧
    (Conv f 1 atTop ↔ 1 < p) := by
  intro f
  have C : ContinuousOn f (Ici 1) := by
    intro x hx
    have z : 0 < x-1/3 := by linarith [show 1 ≤ x from hx]
    exact ((((continuousAt_id.sub continuousAt_const).rpow_const (.inr e)).mul
      (continuousAt_const.add continuous_sin.continuousAt)).div
      ((continuousAt_id.sub continuousAt_const).rpow_const (.inl z.ne'))
      (rpow_pos_of_pos z _).ne').continuousWithinAt
  have H := local_cont ordConnected_Ici C
  have T := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have Y := ((T.const_sub 1).rpow_const (p := p) (.inl (by norm_num))).div
    (((T.div_const 3).const_sub 1).rpow_const (p := 2*p) (.inl (by norm_num))) (by simp)
  norm_num at Y
  have Z : ∀ᶠ x in atTop, kernel p x/2 ≤ f x ∧ f x ≤ 4*kernel p x := by
    filter_upwards [eventually_gt_atTop (1:ℝ),
      Y.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      Y.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 4/3))] with x hx u v
    let c := (1-x⁻¹)^p/(1-x⁻¹/3)^(2*p)
    have A : 1/2 < c := u
    have B : c < 4/3 := v
    have h := zero_lt_one.trans hx
    have k := positive_kernel p h
    have m : f x = c*(2+sin x)*kernel p x := by
      unfold f c kernel
      have i : 0 < x-1 := sub_pos.mpr hx
      have j : 0 < x-1/3 := by linarith
      rw [show 1-x⁻¹ = (x-1)/x by field_simp,show 1-x⁻¹/3 = (x-1/3)/x by field_simp <;> ring,
        div_rpow i.le h.le,div_rpow j.le h.le,show 2*p = p+p by ring,rpow_add h]
      field_simp
    rw [m,div_eq_mul_one_div,mul_comm (kernel p x)]
    exact ⟨mul_le_mul_of_nonneg_right (by nlinarith [neg_one_le_sin x]) k.le,
      mul_le_mul_of_nonneg_right (by nlinarith [sin_le_one x]) k.le⟩
  have I := (example_3_4_3 p).1
  refine ⟨Z,⟨fun t => (conv_power p).mp ?_,fun w => ?_⟩⟩
  · apply theorem_3_4_6_a (infEnd 1) I (g := fun x => 2*f x)
      (fun _ X _ Y l => ((H _ X _ Y l).scale 2).1) _ (scaled (infEnd 1) H t 2)
    filter_upwards [Z,eventually_gt_atTop (0:ℝ)] with x z hx
    exact ⟨(positive_kernel p hx).le,by linarith [z.1]⟩
  apply theorem_3_4_6_a (infEnd 1) H (g := fun x => 4*kernel p x)
    (fun _ X _ Y l => ((I _ X _ Y l).scale 4).1) _ (scaled (infEnd 1) I ((conv_power _).mpr w) 4)
  filter_upwards [Z,eventually_gt_atTop (0:ℝ)] with x z hx
  exact ⟨(half_pos (positive_kernel p hx)).le.trans z.1,z.2⟩
abbrev ShiftedOscillatoryQuotientBetweenPowers := example_3_4_9 -- 168:17-29

end Trench.IntroductionToRealAnalysis.Chapter03
