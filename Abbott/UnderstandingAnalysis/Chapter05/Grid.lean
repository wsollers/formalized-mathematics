import Abbott.UnderstandingAnalysis.Chapter05.Tent

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

noncomputable def bend (f : ℝ → ℝ) (b : ℕ) (n : ℕ) (k : ℤ) :=
  f ((k+2/(b:ℝ))/b^n) - 2*f ((k+1/(b:ℝ))/b^n) + f (k/(b:ℝ)^n)
theorem gridLine (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (k : ℤ) :
    ∃ j : ℤ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((k:ℝ)+t)/(b:ℝ)^n ∈ Icc (j:ℝ) (j+1) := by
  let j := k/(b:ℤ)^n
  have hp : 0 < (b:ℤ)^n := by
    have : 0 < b := by omega
    positivity
  have lo : j*(b:ℤ)^n ≤ k := Int.ediv_mul_le _ hp.ne'
  have hi : k+1 ≤ (j+1)*(b:ℤ)^n := by
    have e := Int.emod_lt_of_pos k hp
    have w := Int.emod_add_ediv_mul k ((b:ℤ)^n)
    unfold j; rw [add_mul,one_mul]; omega
  have a : (j:ℝ)*b^n ≤ k := by exact_mod_cast lo
  have c : (k:ℝ)+1 ≤ (j+1:ℝ)*b^n := by exact_mod_cast hi
  have h : 0 < (b:ℝ)^n := by exact_mod_cast hp
  exact ⟨j,fun t ht ht' => ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩⟩
theorem bendScale (b : ℕ) (hb : 2 ≤ b) {r : ℝ} (hr : 0 ≤ r) (hs : r < 1)
    (n : ℕ) (k : ℤ) : bend (wave b r) b n k = r^n*bend (wave b r) b 0 k := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j,hj⟩ := gridLine b hb (n+1) k
    obtain ⟨u,v,hu⟩ := tentLine j
    have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
    have h : 0 < (b:ℝ) := by linarith
    have aux (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
        wave b r ((k+t)/b^(n+1)) = u*((k+t)/b^(n+1))+v+r*wave b r ((k+t)/b^n) := by
      rw [waveStep _ _ hr hs,hu _ (hj _ ht ht'),show (b:ℝ)*((k+t)/b^(n+1))=(k+t)/b^n by
        rw [pow_succ]; field_simp]
    have z := aux 0 le_rfl zero_le_one
    simp only [add_zero] at z
    rw [pow_succ r,mul_comm (r^n),mul_assoc,← ih]
    unfold bend
    rw [aux (2/b) (by positivity) ((div_le_iff₀ h).mpr (by linarith)),
      aux (1/b) (by positivity) ((div_le_iff₀ h).mpr (by linarith)),z]
    ring
theorem linearError {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ y, |y-x| < δ → |f y-f x-d*(y-x)| ≤ ε*|y-x| := by
  obtain ⟨δ,hδ,ht⟩ := tendsto_nhdsWithin_nhds.mp (theorem_P156L012.mp hd) ε he
  refine ⟨δ,hδ,fun y hy => ?_⟩
  by_cases e : y=x
  · simp [e]
  have h := ht (show y ∈ ({x}ᶜ : Set ℝ) from e) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at h
  have k := mul_le_mul_of_nonneg_right h.le (abs_nonneg (y-x))
  rwa [← abs_mul,sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr e)] at k
theorem gridObstruction (b : ℕ) (hb : 2 ≤ b) {r : ℝ} (hr : 0 ≤ r) (hs : r < 1)
    (hbr : 1 ≤ (b:ℝ)*r) (h : ∀ k, 1 ≤ |bend (wave b r) b 0 k|) (x : ℝ) :
    ¬ DifferentiableAt ℝ (wave b r) x := by
  intro hd
  obtain ⟨δ,hδ,ht⟩ := linearError hd.hasDerivAt (by norm_num : (0:ℝ)<1/8)
  have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h' : (0:ℝ) < b := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (show (b:ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by linarith))
  rw [inv_pow,← one_div] at hn
  let k := ⌊x*b^n⌋
  let B := (b:ℝ)^n
  have hB : 0 < B := by unfold B; positivity
  have aux (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
      |wave b r ((k+t)/B)-wave b r x-deriv (wave b r) x*((k+t)/B-x)| ≤ 1/8*(1/B) := by
    have hm : |(k+t)/B-x| ≤ 1/B := by
      have a : (k:ℝ) ≤ x*B := Int.floor_le _
      have c : x*B < k+1 := Int.lt_floor_add_one _
      rw [abs_le]; constructor <;> field_simp <;> linarith
    exact (ht _ (hm.trans_lt hn)).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have h0 := aux 0 le_rfl zero_le_one
  rw [add_zero,abs_le] at h0
  have h1 := abs_le.mp (aux (1/b) (by positivity) ((div_le_iff₀ h').mpr (by linarith)))
  have h2 := abs_le.mp (aux (2/b) (by positivity) ((div_le_iff₀ h').mpr (by linarith)))
  have upper : |bend (wave b r) b n k| ≤ 1/2*(1/B) := by
    unfold bend
    change |wave b r ((k+2/(b:ℝ))/B)-2*wave b r ((k+1/(b:ℝ))/B)+wave b r (k/B)| ≤ _
    rw [abs_le]; simp only [div_eq_mul_inv] at h0 h1 h2 ⊢; constructor <;> linarith only [h0,h1,h2]
  rw [bendScale b hb hr hs,abs_mul,abs_of_nonneg (pow_nonneg hr n)] at upper
  have lo : 1/B ≤ r^n := by
    rw [div_le_iff₀ hB,mul_comm]; unfold B; rw [← mul_pow]; exact one_le_pow₀ hbr
  linarith [mul_le_mul_of_nonneg_left (h k) (pow_nonneg hr n),one_div_pos.mpr hB]

theorem binaryValues {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (k : ℤ) :
    wave 2 r k = tent k := by
  rw [waveStep _ _ hr hs,show wave 2 r (2*k)=0 by
    simpa [waveZero] using wavePeriod 2 r 0 k]; ring
theorem binaryBend {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (k : ℤ) :
    bend (wave 2 r) 2 0 k = -2*r := by
  norm_num [bend]
  have h : wave 2 r (k+1) = tent (k+1) := by simpa using binaryValues hr hs (k+1)
  rw [h,binaryValues hr hs,waveStep 2 ((k:ℝ)+1/2) hr hs]
  have t : wave 2 r (2*((k:ℝ)+1/2)) = 1 := by
    rw [show 2*((k:ℝ)+1/2) = 1+2*k by ring]
    have e := wavePeriod 2 r 1 k
    norm_num at e
    rw [e,show wave 2 r 1 = 1 by simpa [tentRamp zero_le_one le_rfl] using binaryValues hr hs 1]
  rw [t]
  obtain ⟨u,v,hu⟩ := tentLine k
  rw [hu _ ⟨le_rfl,by linarith⟩,hu _ ⟨by linarith,le_rfl⟩,hu _ ⟨by linarith,by linarith⟩]
  ring

theorem exercise_5_4_7_b (x : ℝ) : ¬ DifferentiableAt ℝ takagi x := by
  apply gridObstruction 2 (by decide) (r := 1/2) (by norm_num) (by norm_num) (by norm_num)
  intro k
  norm_num
  rw [binaryBend (by norm_num) (by norm_num)]
  norm_num
abbrev NowhereDifferentiable := @exercise_5_4_7_b

theorem exercise_5_4_6_a : ¬ DifferentiableAt ℝ takagi 1 ∧ ¬ DifferentiableAt ℝ takagi (1/2) :=
  ⟨exercise_5_4_7_b _,exercise_5_4_7_b _⟩
abbrev HalfAndOne := @exercise_5_4_6_a

theorem exercise_5_4_6_b (k : ℤ) (n : ℕ) : ¬ DifferentiableAt ℝ takagi (k/2^n) := exercise_5_4_7_b _
abbrev DyadicCorners := @exercise_5_4_6_b

end Abbott.UnderstandingAnalysis.Chapter05
