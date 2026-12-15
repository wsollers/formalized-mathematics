import Bartle.RealAnalysis.Chapter05.Continuity
import Mathlib.Topology.Instances.Irrational

/-! §5.1. Dense traces and the finite obstructions to small popcorn values. -/
namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04
open scoped Classical

abbrev splitRat (f g : ℝ → ℝ) (x : ℝ) := if Irrational x then g x else f x

theorem p134_l33 {c : ℝ} {f g : ℝ → ℝ} (p : ContinuousAt f c) (q : ContinuousAt g c) :
    ∃ u v, PathTo univ c u ∧ PathTo univ c v ∧
      (∀ n ≥ 1, ¬ Irrational (u n) ∧ Irrational (v n)) ∧
      Lim (splitRat f g ∘ u) (f c) ∧ Lim (splitRat f g ∘ v) (g c) := by
  obtain ⟨u,v,hu,hv,e,_⟩ := hint_4_1_14_b c
  refine ⟨u,v,hu,hv,e,(p.tendsto.comp hu.1).congr' ?_,(q.tendsto.comp hv.1).congr' ?_⟩
  · exact (eventually_ge_atTop 1).mono fun n hn => (if_neg (e n hn).1).symm
  · exact (eventually_ge_atTop 1).mono fun n hn => (if_pos (e n hn).2).symm

theorem branchTest {c : ℝ} {f g : ℝ → ℝ} (p : ContinuousAt f c) (q : ContinuousAt g c) :
    ContinuousAt (splitRat f g) c ↔ f c = g c := by
  constructor
  · obtain ⟨u,v,hu,hv,_,s,t⟩ := p134_l33 p q
    exact fun h => Classical.byContradiction fun ne => p115_l24 hu hv s t ne ⟨_,full.mp h⟩
  · intro e
    have E : splitRat f g c = g c := by simp [splitRat,e]
    rw [Metric.continuousAt_iff,E]
    intro ε he
    obtain ⟨d,hd,D⟩ := Metric.continuousAt_iff.mp p ε he
    obtain ⟨r,hr,R⟩ := Metric.continuousAt_iff.mp q ε he
    refine ⟨min d r,lt_min hd hr,fun x hx => ?_⟩
    unfold splitRat
    split
    · exact R (lt_min_iff.mp hx).2
    · rw [← e]; exact D (lt_min_iff.mp hx).1

theorem example_5_1_6_g (c : ℝ) : ¬ ContinuousAt (splitRat (fun _ => 1) (fun _ => 0)) c :=
  fun h => one_ne_zero ((branchTest continuousAt_const continuousAt_const).mp h)

def p134_l46 (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q:ℝ) = x then (h.choose.den : ℝ) else 0

theorem denCast (q : ℚ) : p134_l46 q = q.den := by
  have h : ∃ r : ℚ, (r:ℝ) = q := ⟨q,rfl⟩
  have e : h.choose = q := by exact_mod_cast h.choose_spec
  simp [p134_l46,h,e]

theorem denIrr {x : ℝ} (h : Irrational x) : p134_l46 x = 0 :=
  dif_neg (show ¬ ∃ r : ℚ, (r:ℝ) = x from h)

abbrev popcorn (x : ℝ) := 1/p134_l46 x

theorem figure_5_1_2 :
    (∀ q : ℚ, popcorn q = 1/(q.den:ℝ) ∧ 0 < popcorn q ∧ popcorn q ≤ 1) ∧
    ∀ b, Irrational b → popcorn b = 0 := by
  refine ⟨fun q => ?_,fun b h => by simp [popcorn,denIrr h]⟩
  have h : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [popcorn,denCast]
  exact ⟨rfl,by positivity,one_div_le_one_div_of_le zero_lt_one h |>.trans (by simp)⟩

theorem p135_l09 (a b : ℝ) (N : ℕ) :
    {x : ℝ | x ∈ Ioo a b ∧ ¬ Irrational x ∧ p134_l46 x < N}.Finite := by
  let S (n : ℕ) := (fun z : ℤ => (z:ℝ)/n) '' Icc ⌊a*n⌋ ⌈b*n⌉
  have t : (⋃ n ∈ Iio N, S n).Finite :=
    (finite_Iio N).biUnion fun n _ => (finite_Icc _ _).image _
  apply t.subset
  rintro x ⟨hx,hq,h⟩
  obtain ⟨q,rfl⟩ := not_not.mp (show ¬ ¬ ∃ q : ℚ, (q:ℝ) = x from hq)
  rw [denCast] at h
  have hn : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hx
  exact mem_biUnion (show q.den ∈ Iio N by change q.den < N; exact_mod_cast h)
    ⟨q.num,⟨Int.floor_le_iff.mpr (by linarith [(lt_div_iff₀ hn).mp hx.1]),
      Int.le_ceil_iff.mpr (by linarith [(div_lt_iff₀ hn).mp hx.2])⟩,(Rat.cast_def q).symm⟩

theorem avoid {b : ℝ} (h : Irrational b) (N : ℕ) :
    ∀ᶠ x in 𝓝 b, ¬ Irrational x → (N:ℝ) ≤ p134_l46 x := by
  have o := (p135_l09 (b-1) (b+1) N).isClosed.isOpen_compl
  filter_upwards [o.mem_nhds (show b ∈ _ from fun e => e.2.1 h),
    Ioo_mem_nhds (show b-1 < b by linarith) (show b < b+1 by linarith)] with x hx hi hq
  exact le_of_not_gt fun l => hx ⟨hi,hq,l⟩

theorem p135_l12 {b : ℝ} (h : Irrational b) : ContinuousAt popcorn b := by
  rw [ContinuousAt,figure_5_1_2.2 b h,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  filter_upwards [avoid h (n+1)] with x hx
  rw [Real.dist_eq,sub_zero]
  by_cases e : Irrational x
  · simpa [figure_5_1_2.2 _ e] using he
  have H := hx e
  push_cast at H
  have : 0 < p134_l46 x := lt_of_lt_of_le (by positivity) H
  rw [popcorn,abs_of_pos (by positivity)]
  exact (one_div_le_one_div_of_le (by positivity) H).trans_lt hn

theorem example_5_1_6_h {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt popcorn (Ioi 0) b ↔ Irrational b := by
  refine ⟨fun t => ?_,fun h => (p135_l12 h).continuousWithinAt⟩
  rintro ⟨q,hq⟩
  obtain ⟨_,v,_,hv,e,_⟩ := hint_4_1_14_b b
  have s : Lim (popcorn ∘ v) 0 := constImage fun n hn => figure_5_1_2.2 _ (e n hn).2
  have E := tendsto_nhds_unique ((t.continuousAt (Ioi_mem_nhds hb)).tendsto.comp hv.1) s
  exact (figure_5_1_2.1 q).2.1.ne' (hq.symm ▸ E)

theorem exercise_5_1_14 :
    (∀ a b : ℝ, 0 ≤ a → a < b → ∀ M : ℝ, ∃ x ∈ Ioo a b, M < p134_l46 x) ∧
    ∀ c : ℝ, 0 < c → ¬ ContinuousWithinAt p134_l46 (Ioi 0) c := by
  have H (a b : ℝ) (hab : a < b) (M : ℝ) : ∃ x ∈ Ioo a b, M < p134_l46 x := by
    obtain ⟨z,hz,l,r⟩ := Chapter02.corollary_2_4_9 a b hab
    obtain ⟨N,hN⟩ := exists_nat_gt M
    obtain ⟨u,_,hu,_,e,_⟩ := hint_4_1_14_b z
    obtain ⟨n,hn,hi,hd⟩ := ((eventually_ge_atTop 1).and
      (hu.1.eventually ((eventually_mem_set.mpr (Ioo_mem_nhds l r)).and (avoid hz N)))).exists
    exact ⟨_,hi,hN.trans_le (hd (e n hn).1)⟩
  refine ⟨fun a b _ => H a b,fun c hc t => ?_⟩
  obtain ⟨δ,hd,D⟩ := Metric.continuousAt_iff.mp (t.continuousAt (Ioi_mem_nhds hc)) 1 zero_lt_one
  obtain ⟨x,hx,h⟩ := H c (c+δ) (by linarith) (p134_l46 c+1)
  have q := D (show dist x c < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])
  rw [Real.dist_eq,abs_lt] at q
  linarith [q.2]

abbrev TwoDenseTraces := @p134_l33
abbrev DirichletNowhere := @example_5_1_6_g
abbrev ReducedDenominator := @p134_l46
abbrev PopcornGraph := @figure_5_1_2
abbrev SmallDenominators := @p135_l09
abbrev AvoidSpikes := @p135_l12
abbrev ThomaeContinuity := @example_5_1_6_h
abbrev DenominatorUnbounded := @exercise_5_1_14

end
end Bartle.RealAnalysis.Chapter05
