import Bartle.RealAnalysis.Chapter10.Concentration

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Chapter08 Set Real Filter Topology MeasureTheory
open scoped Classical

abbrev smallPower (n : ℕ) (x : ℝ) := x^n/(1+x)^2
abbrev largePower (n : ℕ) (x : ℝ) := n*x^n/(1+x)

theorem exercise_10_4_4_a : Areas smallPower 0 1 0 := by
  have B : ControlsAbs smallPower (fun _ => 1) 0 1 := by
    intro n x i; have := i.1; rw [smallPower,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith [pow_le_one₀ i.1 i.2 (n := n)]
  simpa using constAreas zero_lt_one (L := 0) (fun n => by unfold smallPower; fun_prop (disch := intro x i; have := i.1; positivity)) B
    (fun x i => by simpa [smallPower] using (tendsto_pow_atTop_nhds_zero_of_lt_one i.1.le i.2).div_const ((1+x)^2))

theorem hint_10_4_4_b : (∀ x ∈ Ico (0:ℝ) 1, Tendsto (fun n => largePower n x) atTop (𝓝 0)) ∧
    Tendsto (fun n => largePower n 1) atTop atTop := by
  constructor
  · intro x i; simpa [largePower] using (tendsto_pow_const_mul_const_pow_of_lt_one 1 i.1 i.2).div_const (1+x)
  simpa [largePower] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ)<1+1)

theorem powerBalance (n : ℕ) : HasG (largePower n) 0 1 (1/2-GI (smallPower n) 0 1) := by
  let d (x : ℝ) := (n:ℝ)*x^(n-1)
  have D : Relative (fun x => x^n) d (Icc 0 1) := fun x _ => (hasDerivAt_pow n x).hasDerivWithinAt
  have Q : Relative ratio (fun x => 1/(1+x)^2) (Icc 0 1) := by
    intro x i; apply HasDerivAt.hasDerivWithinAt
    convert! (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) (by linarith [i.1]) using 1
    dsimp only; ring
  have K := (exercise_10_4_4_a.1 n).val zero_le_one
  have R := K.congr (g := fun x => x^n*(1/(1+x)^2)) (fun _ _ => by unfold smallPower; ring)
  have H := (theorem_10_1_15 zero_lt_one D Q).2 ⟨_,R⟩
  rw [R.val zero_le_one] at H
  have E : EqOn (fun t => d t*ratio t) (largePower n) (Icc 0 1) := by
    intro x _; cases n with
    | zero => simp [d,largePower]
    | succ n => simp [d,largePower,ratio,pow_succ]; ring
  convert! H.congr E using 1 <;> norm_num [ratio]

theorem exercise_10_4_4_b : Areas largePower 0 1 (1/2) ∧ ¬ dominatedFamily largePower := by
  have H : Areas largePower 0 1 (1/2) := by
    refine ⟨fun n => ⟨_,powerBalance n⟩,?_⟩
    simpa using (exercise_10_4_4_a.2.const_sub (1/2)).congr (fun n => ((powerBalance n).val zero_le_one).symm)
  refine ⟨H,failsDomination H (by norm_num) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ne (μ := localVol 0 1) 1] with x i j
  exact hint_10_4_4_b.1 x ⟨i.1,lt_of_le_of_ne i.2 j⟩

abbrev convergesAt (u : ℕ → ℝ → ℝ) (x : ℝ) := ∃ L, Tendsto (fun n => u n x) atTop (𝓝 L)

theorem hint_10_4_6 {a b K : ℝ} {u v : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (D : ∀ n x, x ∈ Icc a b → HasDerivWithinAt (u n) (v n x) (Icc a b) x)
    (B : ControlsAbs v (fun _ => K) a b) (T : Pointwise v g (Icc a b)) (x : ℝ) (i : x ∈ Icc a b) :
    Tendsto (fun n => u n x-u n a) atTop (𝓝 (GI g a x)) := by
  rcases i.1.eq_or_lt with rfl|h
  · simp [giSelf]
  have S : Icc a x ⊆ Icc a b := Icc_subset_Icc_right i.2
  have H n := theorem_10_1_9 (f := v n) (F := u n) h countable_empty
    (fun y j => ((D n y (S j)).mono S).continuousWithinAt) (fun y j _ => (D n y (S j)).mono S)
  obtain ⟨L,G,W⟩ := theorem_10_4_5 (I := closed a x h) (u := v) (v := fun n => u n x-u n a) (f := g)
    (fun n => (finiteValue h).mpr (H n)) ((ae_restrict_mem measurableSet_Icc).mono fun _ j => T _ (S j))
    ((finiteValue h).mpr (constG (-K) a x)) ((finiteValue h).mpr (constG K a x))
    (fun n => (ae_restrict_mem measurableSet_Icc).mono fun _ j => abs_le.mp (B n _ (S j)))
  rw [((finiteValue h).mp G).val h.le]; exact W

theorem exercise_10_4_6 {a b K : ℝ} {u v : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (D : ∀ n x, x ∈ Icc a b → HasDerivWithinAt (u n) (v n x) (Icc a b) x)
    (B : ControlsAbs v (fun _ => K) a b) (T : Pointwise v g (Icc a b)) :
    (∀ x ∈ Icc a b, convergesAt u x) ∨ ∀ x ∈ Icc a b, ¬ convergesAt u x := by
  by_cases H : ∃ x ∈ Icc a b, convergesAt u x
  · obtain ⟨c,i,L,k⟩ := H; left; intro x j
    have A := hint_10_4_6 D B T; exact ⟨_,by simpa using (A x j).add (k.sub (A c i))⟩
  exact .inr (fun _ i v => H ⟨_,i,v⟩)

theorem hint_10_4_6_alternating (a b : ℝ) :
    (∀ n : ℕ, ∀ x ∈ Icc a b, HasDerivWithinAt (fun _ => (-1:ℝ)^n) 0 (Icc a b) x) ∧
    ∀ x : ℝ, ¬ convergesAt (fun n _ => (-1)^n) x :=
  ⟨fun _ _ _ => hasDerivWithinAt_const ..,fun _ => Chapter03.alternating⟩

abbrev VanishingWeightedPower := @exercise_10_4_4_a
abbrev PowerBoundaryMass := @exercise_10_4_4_b
abbrev ConvergenceDichotomy := @exercise_10_4_6
abbrev EndpointPowerEscape := @hint_10_4_4_b
abbrev ConvergenceOfIncrements := @hint_10_4_6
abbrev AlternatingConstantSlices := @hint_10_4_6_alternating

end
end Bartle.RealAnalysis.Chapter10
