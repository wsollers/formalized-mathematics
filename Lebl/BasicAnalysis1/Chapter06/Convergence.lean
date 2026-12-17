import Lebl.BasicAnalysis1.Chapter02.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02
open scoped Topology
variable {α : Type*} {S T : Set α} {F G : ℕ → α → ℝ} {f g : α → ℝ}

def definition_6_1_1 (F : ℕ → α → ℝ) (f : α → ℝ) (S : Set α) :=
  ∀ x ∈ S, Lim (fun n => F n x) (f x)
abbrev PointwiseOn := @definition_6_1_1
abbrev PW (F : ℕ → α → ℝ) (f : α → ℝ) (S : Set α) := definition_6_1_1 F f S

theorem p227_l20 (h : PW F f S) (k : PW F g S) : EqOn f g S :=
  fun _ hx => tendsto_nhds_unique (h _ hx) (k _ hx)
abbrev PointwiseUniqueness := @p227_l20

theorem p227_l22 : PW F f T ↔ ∀ x : T, Lim (fun n => F n x) (f x) :=
  ⟨fun h x => h x x.property, fun h x hx => h ⟨x,hx⟩⟩
abbrev PointwiseRestriction := @p227_l22

def evenP (n : ℕ) (x : ℝ) := x^(2*(n+1))
def ends (x : ℝ) : ℝ := if x = -1 ∨ x = 1 then 1 else 0

theorem example_6_1_2 : PW evenP ends (Icc (-1) 1) := by
  intro x hx
  by_cases p : x = -1 ∨ x = 1
  · rcases p with rfl|rfl <;> simp [ends,evenP,pow_mul,Lim]
  have h : x^2 < 1 := by
    have l := lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp p).1)
    have r := lt_of_le_of_ne hx.2 (not_or.mp p).2
    nlinarith
  simpa [ends,p,evenP,pow_mul,Function.comp_def,Lim] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) h).comp (tendsto_add_atTop_nat 1)
abbrev EvenPowerLimit := example_6_1_2

theorem p228_l14 {x : ℝ} (hx : x ∉ Icc (-1:ℝ) 1) :
    Tendsto (fun n => evenP n x) atTop atTop := by
  have h : 1 < x^2 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h|h <;> nlinarith
  simpa [evenP,pow_mul,Function.comp_def] using
    (tendsto_pow_atTop_atTop_of_one_lt h).comp (tendsto_add_atTop_nat 1)
abbrev EvenPowerOutside := @p228_l14

def p228_l18 (u : ℕ → α → ℝ) (n : ℕ) (x : α) := prefixSum (fun k => u k x) (n+1)
abbrev ThroughDegree := @p228_l18

theorem example_6_1_3 :
    PW (p228_l18 (fun k x => x^k)) (fun x => 1/(1-x)) (Ioo (-1:ℝ) 1) ∧
    ∀ x : ℝ, seriesConv (fun k => x^k) ↔ x ∈ Ioo (-1:ℝ) 1 := by
  refine ⟨fun x hx => p087_l38.mp (proposition_2_5_5 hx.1 hx.2), fun x => ⟨?_,
    fun hx => ⟨_,proposition_2_5_5 hx.1 hx.2⟩⟩⟩
  intro h
  exact ⟨lt_of_not_ge fun e => example_2_5_10 (Or.inr e) h,
    lt_of_not_ge fun e => example_2_5_10 (Or.inl e) h⟩
abbrev ExactGeometricDomain := example_6_1_3

theorem p228_l34 (n : ℕ) :
    Continuous (p228_l18 (fun k (x : ℝ) => x^k) n) ∧
    p228_l18 (fun k (x : ℝ) => x^k) n 1 = idx n ∧
    (∀ x : ℝ, x ≠ 1 → (1-x)*(1/(1-x)) = 1) := by
  refine ⟨by unfold p228_l18 prefixSum; fun_prop,by simp [p228_l18,prefixSum,idx],?_⟩
  intro x hx
  field_simp [sub_ne_zero.mpr hx.symm]
abbrev GeometricPrefixAndPole := p228_l34

open Real in
theorem sineNecessary {x a : ℝ} (h : Lim (fun n => sin (idx n*x)) a) : sin x = 0 := by
  by_contra hs
  have t := h.comp (tendsto_add_atTop_nat 1)
  let b := (a-a*cos x)/sin x
  have k : Lim (fun n => cos (idx n*x)) b := by
    refine ((t.sub (h.mul_const (cos x))).div_const (sin x)).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, show idx (n+1)*x = idx n*x + x by
      unfold idx; push_cast; ring, sin_add]
    field_simp
    <;> ring
  have z := (t.mul k).sub ((k.comp (tendsto_add_atTop_nat 1)).mul h)
  have w : Lim (fun _ => sin x) (a*b-b*a) := by
    refine z.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,← sin_sub,show idx (n+1)*x - idx n*x = x by
      unfold idx; push_cast; ring]
  exact hs ((tendsto_nhds_unique tendsto_const_nhds w).trans (by ring))

open Real in
theorem example_6_1_4 (a b : ℝ) (hab : a < b) :
    (∃ x ∈ Icc a b, ¬conv (fun n => sin (idx n*x))) ∧
    Lim (fun n => sin (idx n*0)) 0 ∧ Lim (fun n => sin (idx n*π)) 0 := by
  refine ⟨?_,by simp [Lim],?_⟩
  · by_contra! h
    obtain ⟨d,hd,hu⟩ := exists_between (lt_min (sub_pos.mpr hab) pi_pos)
    obtain ⟨i,j⟩ := lt_min_iff.mp hu
    obtain ⟨_,u⟩ := h a (left_mem_Icc.mpr hab.le)
    obtain ⟨_,v⟩ := h (a+d) ⟨by linarith,by linarith⟩
    apply (sin_pos_of_pos_of_lt_pi hd j).ne'
    have z : sin (a+d-a) = 0 := by
      rw [sin_sub,sineNecessary u,sineNecessary v]; ring
    simpa using z
  · have w (n : ℕ) : sin (idx n*π) = 0 := by simpa [idx] using sin_nat_mul_pi (n+1)
    simp [w,Lim]
abbrev OscillatingSines := example_6_1_4

theorem p229_l04 {I : Set ℝ} (s : I.OrdConnected) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (h : a < b) :
    ¬∃ f, PW (fun n x => Real.sin (idx n*x)) f I := by
  rintro ⟨f,t⟩
  obtain ⟨x,hx,w⟩ := (example_6_1_4 a b h).1
  exact w ⟨f x,t x (s.out ha hb hx)⟩
abbrev NoIntervalSineLimit := @p229_l04

theorem proposition_6_1_5 : PW F f S ↔ ∀ x ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ N, ∀ n ≥ N, |F n x - f x| < ε := by
  simp only [PW,definition_6_1_1,definition_2_1_2]
abbrev PointDependentThreshold := @proposition_6_1_5

abbrev definition_6_1_6 (F : ℕ → α → ℝ) (f : α → ℝ) (S : Set α) :=
  TendstoUniformlyOn F f atTop S
abbrev UniformOn := @definition_6_1_6
abbrev UC (F : ℕ → α → ℝ) (f : α → ℝ) (S : Set α) := definition_6_1_6 F f S

theorem p229_l35 : UC F f S ↔ ∀ ε : ℝ, 0 < ε →
    ∃ N, ∀ n ≥ N, ∀ x ∈ S, |F n x - f x| < ε := by
  simp only [UC,definition_6_1_6,Metric.tendstoUniformlyOn_iff,eventually_atTop,Real.dist_eq]
  constructor <;> intro h ε p <;> obtain ⟨N,t⟩ := h ε p <;>
    exact ⟨N,fun n hn x hx => by rw [abs_sub_comm]; exact t n hn x hx⟩
abbrev CommonThreshold := @p229_l35

theorem proposition_6_1_7 (h : UC F f S) : PW F f S := fun _ hx => h.tendsto_at hx
abbrev UniformImpliesPointwise := @proposition_6_1_7

theorem p230_l05 (h : UC F f S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ S, f x-ε < F n x ∧ F n x < f x+ε := by
  obtain ⟨N,t⟩ := p229_l35.mp h ε he
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  obtain ⟨l,r⟩ := abs_lt.mp (t n hn x hx)
  constructor <;> linarith
abbrev UniformStrip := @p230_l05

theorem uniformMajorant {u : ℕ → ℝ} (t : Lim u 0)
    (w : ∀ n, ∀ x ∈ S, |F n x - f x| ≤ u n) : UC F f S := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,h⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  exact ⟨N,fun n hn x hx => (w n x hx).trans_lt (h n hn)⟩

theorem example_6_1_8 :
    ¬UC evenP ends (Icc (-1) 1) ∧
    ∀ a : ℝ, 0 < a → a < 1 → UC evenP (fun _ => 0) (Icc (-a) a) := by
  constructor
  · intro h
    obtain ⟨N,t⟩ := p229_l35.mp h (1/2) (by norm_num)
    have z : Tendsto (evenP N) (𝓝[<] 1) (𝓝 ((1:ℝ)^(2*(N+1)))) :=
      (continuous_id.pow _).continuousWithinAt
    have w := le_of_tendsto z (b := (1:ℝ)/2) (by
      filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
      have q := t N le_rfl x ⟨hx.1.le,hx.2.le⟩
      simp only [ends,hx.1.ne',hx.2.ne,or_self,if_false,sub_zero] at q
      exact (le_abs_self _).trans q.le)
    norm_num at w
  · intro a ha h
    have s : Lim (fun n => evenP n a) 0 := by
      simpa [ends,ha.ne',h.ne,show a ≠ -1 by linarith] using
        example_6_1_2 a ⟨by linarith,h.le⟩
    refine uniformMajorant s (fun n x hx => ?_)
    rw [sub_zero,evenP,evenP,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) _
abbrev EvenPowersLoseUniformity := example_6_1_8

end Lebl.BasicAnalysis1.Chapter06
