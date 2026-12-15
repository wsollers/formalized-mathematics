import Zoerich.MathematicalAnalysis1.Chapter06.Fundamental

namespace Zoerich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
variable {a b x y : ℝ} {f : ℝ → ℝ} {A : ℝ → ℝ → ℝ}

-- 395:36-38 claim AdditiveOrientation | Diagonal and reversal laws.
theorem p395_l36 (h : definition_6_2_1 A a b) (u : x ∈ Icc a b) (v : y ∈ Icc a b) :
    A x x = 0 ∧ A y x = -A x y := by
  have := h x u x u x u
  constructor <;> linarith [h x u y v x u]

-- 395:39-396:7 claim EndpointDifference | (6.50) An endpoint potential exists exactly for additive functions.
theorem p395_l39 (h : a ≤ b) : definition_6_2_1 A a b ↔
    ∃ F : ℝ → ℝ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, A x y = F y-F x := by
  constructor
  · exact fun k => ⟨A a,fun x hx y hy => by linarith [k a (left_mem_Icc.mpr h) x hx y hy]⟩
  · rintro ⟨F,H⟩ x hx y hy z hz
    rw [H x hx z hz,H x hx y hy,H y hy z hz]; ring

-- 396:9-18 example ContinuousPotential | The potential is precisely the variable-upper-limit integral.
theorem example_6_4_1 (h : Proper f a b) :
    ContinuousOn (p380_l77 f a) (Icc a b) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (∫ t in x..y, f t) = p380_l77 f a y-p380_l77 f a x := by
  refine ⟨lemma_6_2_3 h,fun t ht u hu => ?_⟩
  unfold p380_l77; linarith [p372_l06 h a (left_mem_Icc.mpr h.1.le) t ht u hu]

def bead (t : ℝ) : ℝ := if 1/2 ≤ t then 1 else 0

-- 396:19-36 example PointMass | Right-closed convention and failure of any proper density, witnessed by arbitrarily short intervals ending at the bead.
theorem example_6_4_2 :
    definition_6_2_1 (fun x y => bead y-bead x) 0 1 ∧
    (∀ x y : ℝ, x ≤ y → bead y-bead x = if 1/2 ∈ Ioc x y then 1 else 0) ∧
    ¬ ∃ f, Proper f 0 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      (∫ t in x..y, f t) = bead y-bead x := by
  refine ⟨(p395_l39 zero_le_one).mpr ⟨bead,by intros; rfl⟩,?_,?_⟩
  · intro x y h
    simp only [bead,mem_Ioc]; split_ifs <;> grind
  rintro ⟨f,h,e⟩
  obtain ⟨C,B⟩ := proposition_6_1_1 h
  have H : 0 ≤ C := (abs_nonneg _).trans (B 0 (left_mem_Icc.mpr zero_le_one))
  let δ := 1/(2*(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have k : δ*(2*(C+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have U : 1/2-δ ∈ Icc (0:ℝ) 1 := ⟨by nlinarith,by linarith⟩
  have V : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have L := p376_l25 h B U V
  change |p380_l77 f 0 (1/2)-p380_l77 f 0 (1/2-δ)| ≤ C*|1/2-(1/2-δ)| at L
  rw [← (example_6_4_1 h).2 _ U _ V,e _ U _ V,sub_sub_cancel,
    abs_of_pos hd,show bead (1/2-δ) = 0 from if_neg (by linarith)] at L
  norm_num [bead] at L
  nlinarith

-- 396:34-36 claim BeadDensity | A unit mass in every shrinking left interval has infinite mean density; intervals missing it have zero mass.
theorem p396_l34 :
    Tendsto (fun h : ℝ => (bead (1/2)-bead (1/2-h))/h) (𝓝[>] 0) atTop ∧
    ∀ x y, x ≤ y → (1/2:ℝ) ∉ Ioc x y → (bead y-bead x)/(y-x) = 0 := by
  refine ⟨tendsto_inv_nhdsGT_zero.congr' ?_,fun x y h u => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have : 0 < h := hh
    simp [bead,show ¬ (1/2:ℝ) ≤ 1/2-h by linarith,one_div]
  · rw [example_6_4_2.2.1 _ _ h,if_neg u,zero_div]

def Between (A : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
    A x y ∈ Icc (sInf (f '' Icc x y)*(y-x)) (sSup (f '' Icc x y)*(y-x))

-- 396:39-397:26 proposition IntegralDetermination | Add local extrema bounds and squeeze the fixed total between converging Darboux sums.
theorem proposition_6_4_1 (h : Proper f a b) (u : definition_6_2_1 A a b) (k : Between A f a b) :
    A a b = ∫ x in a..b, f x := by
  haveI := fine_ne h.1
  obtain ⟨F,E⟩ := (p395_l39 h.1.le).mp u
  obtain ⟨L,R⟩ := (proposition_6_1_3 h.1 (proposition_6_1_1 h)).mp (bridge h).2
  have H (p : Division a b) (i : ℕ) (hi : i ∈ Finset.range p.n) :
      F (p.x (i+1))-F (p.x i) ∈ Icc (low f p i*dx p i) (high f p i*dx p i) := by
    have t := Finset.mem_range.mp hi
    rw [← E _ (node_mem p t.le) _ (node_mem p t)]
    exact k _ (node_mem p t.le) _ (node_mem p t) (p.inc i t).le
  rw [E _ (left_mem_Icc.mpr h.1.le) _ (right_mem_Icc.mpr h.1.le)]
  exact le_antisymm (ge_of_tendsto' R (fun q => by
    rw [← telescope q.p F]; exact Finset.sum_le_sum fun i hi => (H q.p i hi).2))
    (le_of_tendsto' L (fun q => by
      rw [← telescope q.p F]; exact Finset.sum_le_sum fun i hi => (H q.p i hi).1))
abbrev AdditiveOrientation := @p395_l36
abbrev EndpointDifference := @p395_l39
abbrev ContinuousPotential := @example_6_4_1
abbrev PointMass := @example_6_4_2
abbrev BeadDensity := @p396_l34
abbrev IntegralDetermination := @proposition_6_4_1
end
end Zoerich.MathematicalAnalysis1.Chapter06
