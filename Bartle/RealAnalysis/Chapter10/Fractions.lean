import Bartle.RealAnalysis.Chapter10.DirichletIntegral
import Bartle.RealAnalysis.Chapter08.Spikes
import Bartle.RealAnalysis.Chapter08.Profiles

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Chapter08 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b L M x : ℝ} {u : ℕ → ℝ → ℝ} {g f : ℝ → ℝ}

def Areas (u : ℕ → ℝ → ℝ) (a b L : ℝ) := (∀ n, G (u n) a b) ∧ Tendsto (fun n => GI (u n) a b) atTop (𝓝 L)
abbrev ControlsAbs (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ) := ∀ n x, x ∈ Icc a b → |u n x| ≤ g x
abbrev Rising (u : ℕ → ℝ → ℝ) (a b : ℝ) := ∀ x ∈ Icc a b, Monotone fun n => u n x
abbrev Falling (u : ℕ → ℝ → ℝ) (a b : ℝ) := ∀ x ∈ Icc a b, Antitone fun n => u n x

theorem areaLimit (p : a < b) (H : ∀ n, G (u n) a b) (K : G g a b) (B : ControlsAbs u g a b)
    (F : HasG f a b L) (T : ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Areas u a b L := by
  obtain ⟨_,V,Z⟩ := theorem_10_4_5 (I := closed a b p) (u := u) (v := fun n => GI (u n) a b) (f := f)
    (fun n => (finiteValue p).mpr ((H n).val p.le)) T ((finiteValue p).mpr ((K.val p.le).scale (-1)))
    ((finiteValue p).mpr (K.val p.le)) (fun n => (ae_restrict_mem measurableSet_Icc).mono fun x i => by simpa using abs_le.mp (B n x i))
  exact ⟨H,by rwa [V.unique ((finiteValue p).mpr F)] at Z⟩

theorem constAreas (p : a < b) (C : ∀ n, ContinuousOn (u n) (Icc a b)) (B : ControlsAbs u (fun _ => M) a b)
    (T : ∀ x ∈ Ioo a b, Tendsto (fun n => u n x) atTop (𝓝 L)) : Areas u a b (L*(b-a)) := by
  apply areaLimit p (fun n => p289_l36 p (.inr (.inl (C n)))) ⟨_,constG M a b⟩ B (constG L a b)
  filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ne (μ := localVol a b) a,Measure.ae_ne (μ := localVol a b) b] with x i j k
  exact T x ⟨lt_of_le_of_ne i.1 (Ne.symm j),lt_of_le_of_ne i.2 k⟩

theorem ratioRange (i : 0 ≤ x) : |ratio x| ≤ 1 := by
  rw [ratio,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]; linarith

theorem ratioMono : StrictMonoOn ratio (Ici 0) := by
  intro x i y j h; change 0 ≤ x at i; change 0 ≤ y at j
  rw [ratio,ratio,div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem exercise_10_4_1_a : Pointwise (zoom ratio) Chapter08.jump (Icc 0 1) ∧ ¬ UniformLimit (zoom ratio) Chapter08.jump (Icc 0 1) ∧
    ControlsAbs (zoom ratio) (fun _ => 1) 0 1 ∧ Rising (zoom ratio) 0 1 ∧ Areas (zoom ratio) 0 1 1 := by
  have B : ControlsAbs (zoom ratio) (fun _ => 1) 0 1 := fun _ _ i => ratioRange (mul_nonneg (Nat.cast_nonneg _) i.1)
  refine ⟨fun _ i => exercise_8_1_3 _ i.1,?_,B,fun x i n m h => ratioMono.monotoneOn
    (mul_nonneg (Nat.cast_nonneg _) i.1) (mul_nonneg (Nat.cast_nonneg _) i.1) (by exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) i.1),?_⟩
  · apply moving (by norm_num : (0:ℝ)<1/2) (fun n => 1/n); intro n h
    have z : (1:ℝ) ≤ n := by exact_mod_cast h
    have w : 0 < 1/(n:ℝ) := by positivity
    exact ⟨⟨w.le,one_div_le_one_div_of_le zero_lt_one z |>.trans_eq (by norm_num)⟩,by
      norm_num [zoom,ratio,Chapter08.jump,w.ne',Nat.ne_of_gt (by omega : 0 < n),mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]⟩
  simpa using constAreas zero_lt_one (L := 1) (fun n => by unfold zoom ratio; fun_prop (disch := intro x i; nlinarith [i.1,Nat.cast_nonneg (α := ℝ) n])) B
    (fun x i => by simpa [Chapter08.jump,i.1.ne'] using exercise_8_1_3 x i.1.le)

abbrev powerRatio (n : ℕ) (x : ℝ) := ratio (x^n)
abbrev reverseRatio (n : ℕ) (x : ℝ) := 1/(1+x^n)
abbrev reverseLimit (x : ℝ) := 1-threshold x

theorem reverseEq (n : ℕ) (i : 0 ≤ x) : reverseRatio n x = 1-powerRatio n x := by
  unfold reverseRatio powerRatio ratio; field_simp; ring

theorem reversePoint (i : 0 ≤ x) : Tendsto (fun n => reverseRatio n x) atTop (𝓝 (reverseLimit x)) :=
  ((exercise_8_1_4 x i).const_sub 1).congr fun n => (reverseEq n i).symm

theorem halfTest (n : ℕ) (p : 1 ≤ n) : halfRoot n ∈ Ioo (0:ℝ) 1 ∧
    powerRatio n (halfRoot n) = 1/3 ∧ reverseRatio n (halfRoot n) = 2/3 := by
  obtain ⟨i,j,_⟩ := halfRoot_spec n p; exact ⟨i,by norm_num [powerRatio,ratio,j],by norm_num [reverseRatio,j]⟩

theorem exercise_10_4_1_b : Pointwise powerRatio threshold (Icc 0 2) ∧ ¬ UniformLimit powerRatio threshold (Icc 0 2) ∧
    ControlsAbs powerRatio (fun _ => 1) 0 2 ∧ ¬ SequenceMono powerRatio (Icc 0 2) ∧ Areas powerRatio 0 2 1 := by
  have B : ControlsAbs powerRatio (fun _ => 1) 0 2 := fun _ _ i => ratioRange (pow_nonneg i.1 _)
  have p : (0:ℝ)<2 := by norm_num
  refine ⟨fun _ i => exercise_8_1_4 _ i.1,?_,B,?_,?_⟩
  · apply moving (by norm_num : (0:ℝ)<1/3) halfRoot; intro n i; obtain ⟨q,z,_⟩ := halfTest n i
    exact ⟨⟨q.1.le,by linarith [q.2]⟩,by norm_num [z,threshold,q.2]⟩
  · rintro (m|m)
    · have H := m (1/2) (by norm_num) (by decide : 1 ≤ (2:ℕ)); norm_num [powerRatio,ratio] at H
    have H := m 2 (by norm_num) (by decide : 1 ≤ (2:ℕ)); norm_num [powerRatio,ratio] at H
  have F := theorem_10_1_3 p (lemma_7_2_4 zero_le_one (by norm_num : (1:ℝ) ≤ 2) le_rfl Ioo_subset_Icc_self Subset.rfl)
  norm_num at F; apply areaLimit p (fun n => p289_l36 p (.inr (.inl (by
    unfold powerRatio ratio; fun_prop (disch := intro x i; have := i.1; positivity))))) ⟨_,constG 1 0 2⟩ B F
  filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ne (μ := localVol 0 2) 1] with x i j
  rcases j.lt_or_gt with k|k
  · simpa [elementary,threshold,k,k.not_ge] using exercise_8_1_4 x i.1
  simpa [elementary,threshold,k.not_gt,k.ne',k.le,i.2] using exercise_8_1_4 x i.1

theorem revBound (n : ℕ) (i : 0 ≤ x) : |reverseRatio n x| ≤ 1 := by
  rw [reverseRatio,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]; linarith [pow_nonneg i n]
theorem revUp (i : x ∈ Icc (0:ℝ) 1) : Monotone fun n => reverseRatio n x := by
  intro m n h; unfold reverseRatio; exact one_div_le_one_div_of_le (by have := i.1; positivity)
    (add_le_add_right (pow_le_pow_of_le_one i.1 i.2 h) _)

theorem revFail (p : 1 ≤ b) : ¬ UniformLimit reverseRatio reverseLimit (Icc 0 b) := by
  apply moving (by norm_num : (0:ℝ)<1/3) halfRoot; intro n i; obtain ⟨q,_,z⟩ := halfTest n i
  exact ⟨⟨q.1.le,q.2.le.trans p⟩,by norm_num [z,reverseLimit,threshold,q.2]⟩

theorem exercise_10_4_1_c : Pointwise reverseRatio reverseLimit (Icc 0 1) ∧ ¬ UniformLimit reverseRatio reverseLimit (Icc 0 1) ∧
    ControlsAbs reverseRatio (fun _ => 1) 0 1 ∧ Rising reverseRatio 0 1 ∧ Areas reverseRatio 0 1 1 := by
  have B : ControlsAbs reverseRatio (fun _ => 1) 0 1 := fun _ _ i => revBound _ i.1
  refine ⟨fun _ i => reversePoint i.1,revFail le_rfl,B,fun _ => revUp,?_⟩
  simpa using constAreas zero_lt_one (L := 1) (fun n => by unfold reverseRatio; fun_prop (disch := intro x i; have := i.1; positivity)) B
    (fun x i => by simpa [reverseLimit,threshold,i.2] using reversePoint i.1.le)

theorem exercise_10_4_1_d : Pointwise reverseRatio reverseLimit (Icc 0 2) ∧ ¬ UniformLimit reverseRatio reverseLimit (Icc 0 2) ∧
    ControlsAbs reverseRatio (fun _ => 1) 0 2 ∧ ¬ SequenceMono reverseRatio (Icc 0 2) ∧ Areas reverseRatio 0 2 1 := by
  obtain ⟨_,_,_,_,H,T⟩ := exercise_10_4_1_b
  have E (n : ℕ) := ((constG 1 0 2).sub ((H n).val (by norm_num))).congr (g := reverseRatio n) (fun _ i => (reverseEq n i.1).symm)
  refine ⟨fun _ i => reversePoint i.1,revFail (by norm_num),fun _ _ i => revBound _ i.1,?_,fun n => ⟨_,E n⟩,?_⟩
  · rintro (m|m)
    · have V := m 2 (by norm_num) (by decide : 1 ≤ (2:ℕ)); norm_num [reverseRatio] at V
    have V := m (1/2) (by norm_num) (by decide : 1 ≤ (2:ℕ)); norm_num [reverseRatio] at V
  convert! (T.const_sub (1*(2-0))).congr (fun n => ((E n).val (by norm_num)).symm) using 1 <;> norm_num

theorem example_10_4_6_b : Areas (fun n x => (x^n+1)/(x^n+3)) 0 1 (1/3) := by
  have B : ControlsAbs (fun n x => (x^n+1)/(x^n+3)) (fun _ => 1) 0 1 := by
    intro n x i; have := i.1; rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]; linarith
  simpa using constAreas zero_lt_one (L := 1/3) (fun n => by fun_prop (disch := intro x i; have := i.1; positivity)) B
    (fun x i => by have W := tendsto_pow_atTop_nhds_zero_of_lt_one i.1.le i.2
                   simpa [Pi.div_def] using (W.add_const 1).div (W.add_const 3) (by norm_num))

abbrev BoundedPowerRatioLimit := @example_10_4_6_b
abbrev RisingRationalJump := @exercise_10_4_1_a
abbrev TwoSidedPowerThreshold := @exercise_10_4_1_b
abbrev RisingReverseRatio := @exercise_10_4_1_c
abbrev DecreasingSideSwitch := @exercise_10_4_1_d

end
end Bartle.RealAnalysis.Chapter10
