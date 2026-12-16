import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Jump
import Mathlib.Order.Monotone.Extension
import Mathlib.MeasureTheory.Function.Floor

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory
variable {f : ℝ → ℝ} {B : ℝ}

theorem helper_representative (D : ∀ x, |f x| ≤ B) {s : Set ℝ}
    (M : MonotoneOn f s ∨ AntitoneOn f s) :
    ∃ g : ℝ → ℝ, (Monotone g ∨ Antitone g) ∧ EqOn f g s := by
  have L : BddBelow (f '' s) := ⟨-B,by rintro _ ⟨x,_,rfl⟩; exact (abs_le.mp (D x)).1⟩
  have U : BddAbove (f '' s) := ⟨B,by rintro _ ⟨x,_,rfl⟩; exact (abs_le.mp (D x)).2⟩
  rcases M with h|h
  · obtain ⟨g,m,e⟩ := h.exists_monotone_extension L U
    exact ⟨g,.inl m,e⟩
  · obtain ⟨g,m,e⟩ := h.exists_antitone_extension L U
    exact ⟨g,.inr m,e⟩
noncomputable abbrev MonotoneRepresentative := @helper_representative

theorem exercise_8_17 (P : Function.Periodic f (2*π)) (C : Measurable f)
    (D : ∀ x, |f x| ≤ B) (M : MonotoneOn f (Ico (-π) π) ∨ AntitoneOn f (Ico (-π) π))
    (x : ℝ) :
    ∃ a b : ℂ, Tendsto (fun t => (f (x-t):ℂ)) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t => (f (x+t):ℂ)) (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun n => FourierPartialSum (fun y => (f y:ℂ)) n x) atTop (𝓝 ((a+b)/2)) := by
  obtain ⟨g,m,e⟩ := helper_representative D M
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x (-π)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x (-π)
  rw [show -π+2*π=π by ring] at hj hk
  let u := x-j • (2*π)
  let v := x-k • (2*π)
  change u ∈ Ioc (-π) π at hj
  change v ∈ Ico (-π) π at hk
  have A : ∃ a b : ℝ, Tendsto g (𝓝[<] u) (𝓝 a) ∧ Tendsto g (𝓝[>] v) (𝓝 b) := by
    rcases m with h|h <;> exact ⟨_,_,h.tendsto_nhdsLT u,h.tendsto_nhdsGT v⟩
  obtain ⟨a,b,l,r⟩ := A
  have T : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have U : Tendsto (fun t => u-t) (𝓝[>] 0) (𝓝[<] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using T.const_sub u,by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self u ht⟩
  have V : Tendsto (fun t => v+t) (𝓝[>] 0) (𝓝[>] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using T.const_add v,by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_add_of_pos_right v ht⟩
  have L : Tendsto (fun t => (f (x-t):ℂ)) (𝓝[>] 0) (𝓝 (a:ℂ)) := by
    apply ((Complex.continuous_ofReal.tendsto a).comp (l.comp U)).congr'
    filter_upwards [self_mem_nhdsWithin,T.eventually (gt_mem_nhds (sub_pos.mpr hj.1))]
      with t ht h
    change 0 < t at ht
    change (g (u-t):ℂ) = _
    rw [← e (show u-t ∈ Ico (-π) π from ⟨by linarith,by linarith [hj.2]⟩),
      show u-t = x-t-j • (2*π) by unfold u; abel,(P.zsmul j).sub_eq]
  have R : Tendsto (fun t => (f (x+t):ℂ)) (𝓝[>] 0) (𝓝 (b:ℂ)) := by
    apply ((Complex.continuous_ofReal.tendsto b).comp (r.comp V)).congr'
    filter_upwards [self_mem_nhdsWithin,T.eventually (gt_mem_nhds (sub_pos.mpr hk.2))]
      with t ht h
    change 0 < t at ht
    change (g (v+t):ℂ) = _
    rw [← e (show v+t ∈ Ico (-π) π from ⟨by linarith [hk.1],by linarith⟩),
      show v+t = x+t-k • (2*π) by unfold v; abel,(P.zsmul k).sub_eq]
  exact ⟨a,b,L,R,helper_monotone_pair P C D M L R⟩
noncomputable abbrev MonotoneFourier := @exercise_8_17

theorem exercise_8_17_local (P : Function.Periodic f (2*π)) (C : AEMeasurable f volume)
    (D : ∀ x, |f x| ≤ B) {α β x : ℝ} (H : Ioo α β ⊆ Ico (-π) π)
    (M : MonotoneOn f (Ioo α β) ∨ AntitoneOn f (Ioo α β)) (hx : x ∈ Ioo α β) :
    ∃ a b : ℂ, Tendsto (fun t => (f (x-t):ℂ)) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t => (f (x+t):ℂ)) (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun n => FourierPartialSum (fun y => (f y:ℂ)) n x) atTop (𝓝 ((a+b)/2)) := by
  obtain ⟨g,m,e⟩ := helper_representative D M
  let r := toIcoMod two_pi_pos (-π)
  let w := g ∘ r
  have Q : Function.Periodic w (2*π) := fun y => congrArg g (toIcoMod_periodic two_pi_pos (-π) y)
  have J : Measurable r := by
    change Measurable (fun t => toIcoMod two_pi_pos (-π) t)
    simp_rw [toIcoMod_eq_add_fract_mul]
    exact measurable_const.add (((measurable_id.sub_const (-π)).div_const (2*π)).fract.mul_const _)
  have W : Measurable w := (m.elim Monotone.measurable Antitone.measurable).comp J
  have E : EqOn w g (Ico (-π) π) := by
    intro y hy
    exact congrArg g ((toIcoMod_eq_self two_pi_pos).mpr (by simpa [show -π+2*π=π by ring] using hy))
  have Y : MonotoneOn w (Ico (-π) π) ∨ AntitoneOn w (Ico (-π) π) := by
    rcases m with A|A
    · exact Or.inl fun _ hu _ hv h => by rw [E hu,E hv];exact A h
    · exact Or.inr fun _ hu _ hv h => by rw [E hu,E hv];exact A h
  let K := |g (-π)|+|g π|
  have F (y : ℝ) : |w y| ≤ K := by
    have R : r y ∈ Ico (-π) π := by
      simpa [r,show -π+2*π=π by ring] using toIcoMod_mem_Ico two_pi_pos (-π) y
    change |g (r y)| ≤ |g (-π)| + |g π|
    rcases m with A|A
    · exact abs_le.mpr ⟨by linarith [A R.1,neg_le_abs (g (-π)),abs_nonneg (g π)],
        by linarith [A R.2.le,le_abs_self (g π),abs_nonneg (g (-π))]⟩
    · exact abs_le.mpr ⟨by linarith [A R.2.le,neg_le_abs (g π),abs_nonneg (g (-π))],
        by linarith [A R.1,le_abs_self (g (-π)),abs_nonneg (g π)]⟩
  have Z : (fun y => (f y:ℂ)) =ᶠ[𝓝 x] (fun y => (w y:ℂ)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [E (H hy),e hy]
  obtain ⟨a,b,L,R,T⟩ := exercise_8_17 Q W F Y x
  have G : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have A : Tendsto (fun t => x-t) (𝓝[>] 0) (𝓝 x) := by simpa using G.const_sub x
  have U : Tendsto (fun t => x+t) (𝓝[>] 0) (𝓝 x) := by simpa using G.const_add x
  refine ⟨a,b,L.congr' (Z.symm.comp_tendsto A),R.congr' (Z.symm.comp_tendsto U),?_⟩
  have V := localization (B := B) (K := K)
    (fun y => by simp [P y]) (fun y => by simp [Q y])
    (Complex.continuous_ofReal.measurable.comp_aemeasurable C)
    (Complex.continuous_ofReal.measurable.comp W).aemeasurable
    (fun y => by simpa using D y) (fun y => by simpa using F y) Z
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using V.add T
noncomputable abbrev LocalMonotoneFourier := @exercise_8_17_local

theorem exercise_8_17_both_bounds (P : Function.Periodic f (2*π)) (C : Measurable f)
    (D : ∀ x, |f x| ≤ B) (M : MonotoneOn f (Ico (-π) π) ∨ AntitoneOn f (Ico (-π) π))
    (m : ℤ) : |(m:ℝ)| * ‖FourierCoefficient (fun x => (f x:ℂ)) m‖ ≤ B := by
  by_cases h : m = 0
  · simpa [h] using (abs_nonneg _).trans (D 0)
  have N : 0 < m.natAbs := by omega
  have H : m = m.natAbs ∨ m = -(m.natAbs:ℤ) := by omega
  have E : |(m:ℝ)| = m.natAbs := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [E]
  rcases M with A|A
  · exact exercise_8_17_bound P C D A N H
  have T := exercise_8_17_bound (f := -f) (B := B) (fun t => by simp [P t]) C.neg
    (fun t => by simpa using D t) (fun _ hu _ hv e => neg_le_neg (A hu hv e)) N H
  rwa [helper_negative_coeff,norm_neg] at T
noncomputable abbrev BothSignsCoefficientBound := @exercise_8_17_both_bounds

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
