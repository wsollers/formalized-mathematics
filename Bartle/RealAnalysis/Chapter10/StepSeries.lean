import Bartle.RealAnalysis.Chapter10.Absolute
import Mathlib.Analysis.SpecificLimits.Normed

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Set Real Filter Topology MeasureTheory Chapter05 Chapter07
open scoped Classical
variable {c v : ℕ → ℝ} {x y L : ℝ}

/-- Index zero carries the first summand. -/
def partials (v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, v i
def stepsAt (c v : ℕ → ℝ) (x : ℝ) :=
  if h : ∃ n, x ∈ Ico (c n) (c (n+1)) then v h.choose/(c (h.choose+1)-c h.choose) else 0

theorem onStep (m : StrictMono c) (v : ℕ → ℝ) {n} (i : x ∈ Ico (c n) (c (n+1))) :
    stepsAt c v x = v n/(c (n+1)-c n) := by
  have h : ∃ k, x ∈ Ico (c k) (c (k+1)) := ⟨_,i⟩
  have z : h.choose = n := by
    have a := m.lt_iff_lt.mp (h.choose_spec.1.trans_lt i.2)
    have b := m.lt_iff_lt.mp (i.1.trans_lt h.choose_spec.2); omega
  rw [stepsAt,dif_pos h,z]

theorem absSteps (c v : ℕ → ℝ) (m : StrictMono c) : (fun t => |stepsAt c v t|) = stepsAt c (fun n => |v n|) := by
  funext x; unfold stepsAt; split_ifs with h
  · rw [abs_div,abs_of_pos (sub_pos.mpr (m (Nat.lt_succ_self _)))]
  simp

theorem findStep (z : c 0 = 0) (i : 0 ≤ x) (j : ∃ k, x < c k) : ∃ n, x ∈ Ico (c n) (c (n+1)) := by
  have p : Nat.find j ≠ 0 := fun h => by have y := Nat.find_spec j; rw [h,z] at y; exact i.not_gt y
  exact ⟨Nat.find j-1,not_lt.mp (Nat.find_min j (by omega)),by rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec j⟩

theorem stepPiece (m : StrictMono c) (v : ℕ → ℝ) {n} (i : x ∈ Icc (c n) (c (n+1))) :
    HasG (stepsAt c v) (c n) x (v n/(c (n+1)-c n)*(x-c n)) := by
  rcases i.1.eq_or_lt with rfl|k
  · simpa using selfG (stepsAt c v) (c n)
  have A := countableG (f := fun t => stepsAt c v t-v n/(c (n+1)-c n)) (countable_singleton (c (n+1))) k
    (fun t j q => sub_eq_zero.mpr (onStep m v ⟨j.1,lt_of_le_of_ne (j.2.trans i.2) q⟩))
  simpa using A.add (constG (v n/(c (n+1)-c n)) (c n) x)

theorem stepFull (m : StrictMono c) (z : c 0 = 0) (v : ℕ → ℝ) (n : ℕ) :
    HasG (stepsAt c v) 0 (c n) (partials v n) := by
  induction n with
  | zero => simpa [z,partials] using selfG (stepsAt c v) 0
  | succ n ih =>
    have p := m (Nat.lt_succ_self n); have q : 0 ≤ c n := z ▸ m.monotone (Nat.zero_le n)
    have A := ih.join q p.le (stepPiece m v (right_mem_Icc.mpr p.le))
    simpa [partials,Finset.sum_range_succ,div_mul_cancel₀ _ (sub_pos.mpr p).ne'] using A

theorem stepPrefix (m : StrictMono c) (z : c 0 = 0) (v : ℕ → ℝ) {n} (i : x ∈ Ico (c n) (c (n+1))) :
    ∃ r, |r| ≤ |v n| ∧ HasG (stepsAt c v) 0 x (partials v n+r) := by
  refine ⟨_,?_,(stepFull m z v n).join (z ▸ m.monotone (Nat.zero_le n)) i.1 (stepPiece m v ⟨i.1,i.2.le⟩)⟩
  have p := sub_pos.mpr (m (Nat.lt_succ_self n))
  rw [abs_mul,abs_div,abs_of_pos p,abs_of_nonneg (sub_nonneg.mpr i.1),div_mul_eq_mul_div,div_le_iff₀ p]
  exact mul_le_mul_of_nonneg_left (sub_le_sub i.2.le le_rfl) (abs_nonneg _)

theorem stepEnd (m : StrictMono c) (z : c 0 = 0) {D : Filter ℝ} (d : ∀ n, ∀ᶠ x in D, c n < x)
    (i : ∀ᶠ x in D, ∃ k, x < c k) (t : Tendsto (partials v) atTop (𝓝 L)) :
    Tendsto (GI (stepsAt c v) 0) D (𝓝 L) := by
  have s : Tendsto v atTop (𝓝 0) := by
    simpa [Function.comp_def,partials,Finset.sum_range_succ] using (t.comp (tendsto_add_atTop_nat 1)).sub t
  apply Metric.tendsto_nhds.mpr; intro e p
  obtain ⟨N,U⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp t _ (half_pos p)).and (Metric.tendsto_nhds.mp s _ (half_pos p)))
  filter_upwards [d N,d 0,i] with x hx h j
  rw [z] at h; obtain ⟨n,k⟩ := findStep z h.le j
  have R := U n (Nat.le_of_lt_succ (m.lt_iff_lt.mp (hx.trans k.2)))
  obtain ⟨r,y,B⟩ := stepPrefix m z v k
  rw [B.val h.le,Real.dist_eq]; simp only [Real.dist_eq,sub_zero] at R
  rw [show partials v n+r-L = partials v n-L+r by ring]; exact (abs_add_le ..).trans_lt (by linarith)

def dyad (n : ℕ) : ℝ := 1-1/2^n
abbrev dyadic := stepsAt dyad

theorem dyadM : StrictMono dyad := strictMono_nat_of_lt_succ fun n => by
  unfold dyad; rw [pow_succ]; have h : 0 < (2:ℝ)^n := by positivity
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt h (by linarith)) _

theorem dyadT : Tendsto dyad atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · unfold dyad; simpa [div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_sub 1
  exact Eventually.of_forall fun n => (show dyad n < 1 from sub_lt_self _ (by positivity : (0:ℝ) < 1/2^n))

theorem figure_10_2_1 (v : ℕ → ℝ) : dyadic v 1 = 0 ∧ ∀ n, ∀ t ∈ Ico (dyad n) (dyad (n+1)),
    dyadic v t = 2^(n+1)*v n := by
  constructor
  · apply dif_neg; rintro ⟨n,i⟩; exact (sub_lt_self _ (by positivity : (0:ℝ) < 1/2^(n+1))).asymm i.2
  intro n t i; rw [dyadic,onStep dyadM v i]; unfold dyad; rw [pow_succ]; field_simp; ring

theorem p301_l53 (v : ℕ → ℝ) {n} (i : x ∈ Ico (dyad n) (dyad (n+1))) :
    ∃ r, |r| ≤ |v n| ∧ HasG (dyadic v) 0 x (partials v n+r) := stepPrefix dyadM (by simp [dyad]) v i

theorem example_10_2_2_a : HasG (dyadic v) 0 1 L ↔ Tendsto (partials v) atTop (𝓝 L) := by
  rw [theorem_10_2_1 zero_lt_one]; have z : dyad 0 = 0 := by simp [dyad]
  have j {t : ℝ} (p : t < 1) := (dyadT.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p))).exists
  constructor
  · exact fun h => (h.2.comp dyadT).congr (fun n => (stepFull dyadM z v n).val (z ▸ dyadM.monotone (Nat.zero_le n)))
  intro h; refine ⟨fun t i => ?_,stepEnd dyadM z (fun n => mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show dyad n < 1 from sub_lt_self _ (by positivity)))) ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 from self_mem_nhdsWithin).mono fun _ p => j p) h⟩
  obtain ⟨n,k⟩ := findStep z i.1.le (j i.2); obtain ⟨_,_,A⟩ := p301_l53 v k; exact ⟨_,A⟩

theorem example_10_2_2_b : HasG (fun x => |dyadic v x|) 0 1 L ↔ Tendsto (partials (fun n => |v n|)) atTop (𝓝 L) := by
  rw [dyadic,absSteps _ _ dyadM]; exact example_10_2_2_a

def alternatingTerm (n : ℕ) := (-1:ℝ)^(n+1)/(n+1:ℝ)
theorem p302_l13 : G (dyadic alternatingTerm) 0 1 ∧ ¬ G (fun x => |dyadic alternatingTerm x|) 0 1 := by
  have m : Antitone fun n : ℕ => 1/(n+1:ℝ) := fun _ _ h => one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨A,h⟩ := m.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨⟨-A,example_10_2_2_a.mpr (by apply h.neg.congr; intro n; unfold partials; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; simp [alternatingTerm,pow_succ,div_eq_mul_inv])⟩,?_⟩
  rintro ⟨L,T⟩; have U := example_10_2_2_b.mp T
  have D : Tendsto (partials (fun n => |alternatingTerm n|)) atTop atTop := by
    have E (n : ℕ) : |alternatingTerm n| = 1/(n+1:ℝ) := by
      rw [alternatingTerm,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ)<n+1)]; simp
    unfold partials
    simpa [E] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact not_tendsto_nhds_of_tendsto_atTop D _ U

theorem exercise_10_2_11_a : G (dyadic alternatingTerm) 0 1 ∧ ¬ G (fun x => max (dyadic alternatingTerm x) 0) 0 1 := by
  refine ⟨p302_l13.1,fun h => p302_l13.2 ?_⟩
  apply ((h.scale 2).sub p302_l13.1).congr; intro t _; dsimp only; rw [abs_eq_max_neg]; simp only [max_def]; split_ifs <;> linarith

theorem exercise_10_2_11_b {f} (h : Leb f 0 1) : Leb (fun x => max (f x) 0) 0 1 :=
  (theorem_10_2_7 zero_lt_one h ((p302_l35 zero_lt_one).mpr (integrable_zero ..))).1

abbrev OrderedSeriesOnDyadicSteps := @example_10_2_2_a
abbrev DyadicStepGraph := @figure_10_2_1
abbrev PartialRectangleError := @p301_l53
abbrev AbsoluteDyadicSteps := @example_10_2_2_b
abbrev ConditionalGaugeSeries := @p302_l13
abbrev PositivePartGaugeFailure := @exercise_10_2_11_a
abbrev PositivePartLebesgueClosure := @exercise_10_2_11_b

end
end Bartle.RealAnalysis.Chapter10
