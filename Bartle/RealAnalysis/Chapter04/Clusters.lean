import Bartle.RealAnalysis.Chapter02.Archimedes
import Bartle.RealAnalysis.Chapter03.Limits
import Mathlib.Topology.DiscreteSubset

/-! §4.1. The book's cluster point is an accumulation point, not just a closure point. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Chapter03

abbrev Accum (A : Set ℝ) (c : ℝ) := AccPt c (𝓟 A)
abbrev approach (A : Set ℝ) (c : ℝ) := 𝓝[A \ {c}] c
abbrev PathTo (A : Set ℝ) (c : ℝ) (u : SeqR) :=
  Lim u c ∧ ∀ n ≥ 1, u n ∈ A ∧ u n ≠ c

variable {A : Set ℝ} {c x : ℝ} {u : SeqR}

theorem p108_l47 : Lim u c ↔ ∀ ε > 0, ∀ᶠ n in atTop, |u n - c| < ε := by
  simp only [Lim, Metric.tendsto_nhds, Real.dist_eq]

theorem definition_4_1_1 : Accum A c ↔ ∀ δ > 0, ∃ x ∈ A, x ≠ c ∧ |x - c| < δ := by
  rw [Accum, accPt_iff_nhds]
  constructor
  · intro h δ hd
    obtain ⟨x,⟨hx,hA⟩,hn⟩ := h _ (Metric.ball_mem_nhds c hd)
    exact ⟨x,hA,hn,by simpa [Metric.mem_ball,Real.dist_eq] using hx⟩
  · intro h U hU
    obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨x,hA,hn,hx⟩ := h δ hd
    exact ⟨x,⟨hs (by simpa [Metric.mem_ball,Real.dist_eq] using hx),hA⟩,hn⟩

theorem strip {r : ℝ} : x ∈ Ioo (c-r) (c+r) ↔ |x-c| < r := by
  rw [mem_Ioo,abs_lt]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem p109_l55 : Accum A c ↔ ∀ δ > 0, ∃ x ∈ A, x ≠ c ∧ x ∈ Ioo (c-δ) (c+δ) := by
  simp only [definition_4_1_1,strip]

theorem p109_l59 : Accum (A \ {c}) c ↔ Accum A c := by
  have e : (A \ {c}) \ {c} = A \ {c} :=
    Subset.antisymm diff_subset fun _ h => ⟨h,h.2⟩
  simp only [Accum, accPt_principal_iff_nhdsWithin, e]

theorem example_4_1_3_b (h : A.Finite) (c : ℝ) : ¬ Accum A c :=
  fun ha => Set.Infinite.of_accPt ha h

theorem p109_l63 :
    (∀ c, ¬ Accum ({1,2} : Set ℝ) c) ∧
    ∀ c ∈ ({1,2} : Set ℝ), ∀ x ∈ ({1,2} : Set ℝ), |x-c| < 1/2 → x = c := by
  refine ⟨example_4_1_3_b (by simp), ?_⟩
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro c (rfl|rfl) x (rfl|rfl) <;> norm_num

theorem alongPath (h : PathTo A c u) : Tendsto u atTop (approach A c) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.1,(eventually_ge_atTop 1).mono fun n hn => h.2 n hn⟩

theorem choosePath {P : ℝ → Prop}
    (h : ∀ δ > 0, ∃ x ∈ A, x ≠ c ∧ |x-c| < δ ∧ P x) :
    ∃ u, PathTo A c u ∧ ∀ n ≥ 1, |u n-c| < 1/(n:ℝ) ∧ P (u n) := by
  choose v hv hn hvd hp using fun n : ℕ+ => h (1/(n.val:ℝ)) (by positivity)
  obtain ⟨u,hu⟩ := p065_l17 v
  have E (n : ℕ) (k : 1 ≤ n) : u n = v ⟨n,k⟩ := hu ⟨n,k⟩
  have H (n : ℕ) (k : 1 ≤ n) : |u n-c| < 1/(n:ℝ) ∧ P (u n) := by
    rw [E n k]
    exact ⟨hvd ⟨n,k⟩, hp ⟨n,k⟩⟩
  refine ⟨u,⟨p108_l47.mpr ?_, fun n k => ?_⟩, H⟩
  · intro ε he
    have l : Lim (fun n => 1/(n:ℝ)) 0 := tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1,l.eventually (gt_mem_nhds he)] with n hn' hε
    exact (H n hn').1.trans hε
  · rw [E n k]
    exact ⟨hv ⟨n,k⟩,hn ⟨n,k⟩⟩

theorem theorem_4_1_2 : Accum A c ↔ ∃ u, PathTo A c u := by
  constructor
  · intro h
    obtain ⟨u,hu,_⟩ := choosePath (A := A) (c := c) (P := fun _ => True) (by
      simpa using definition_4_1_1.mp h)
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    exact accPt_principal_iff_nhdsWithin.mpr (alongPath hu).neBot

theorem intervalAccum {a b : ℝ} (h : a < b) (hc : c ∈ Icc a b)
    (d : ∀ l r : ℝ, a ≤ l → l < r → r ≤ b → ∃ x ∈ A, l < x ∧ x < r) : Accum A c := by
  apply p109_l55.mpr
  intro δ hd
  rcases hc with ⟨hl,hr⟩
  rcases hr.eq_or_lt with e|e
  · obtain ⟨x,hx,h₁,h₂⟩ := d (max a (c-δ)) c (le_max_left _ _)
      (max_lt (by linarith) (by linarith)) hr
    exact ⟨x,hx,h₂.ne, (max_lt_iff.mp h₁).2,by linarith⟩
  · obtain ⟨x,hx,h₁,h₂⟩ := d c (min b (c+δ)) hl (lt_min e (by linarith)) (min_le_left _ _)
    exact ⟨x,hx,h₁.ne',by linarith,(lt_min_iff.mp h₂).2⟩

theorem openIntervalAccum {a b : ℝ} (h : a < b) (hc : c ∈ Icc a b) :
    Accum (Ioo a b) c := by
  apply intervalAccum h hc
  intro l r hl e hr
  obtain ⟨x,hx,hy⟩ := exists_between e
  exact ⟨x,⟨hl.trans_lt hx,hy.trans_le hr⟩,hx,hy⟩

theorem accumMono {B : Set ℝ} (h : Accum A c) (s : A ⊆ B) : Accum B c :=
  h.mono (principal_mono.mpr s)

theorem fullAccum (c : ℝ) : Accum univ c :=
  accumMono (openIntervalAccum (a := c-1) (b := c+1) (by linarith)
    ⟨by linarith,by linarith⟩) (subset_univ _)

theorem rightAccum {a : ℝ} (ha : a ≤ c) : Accum (Ioi a) c :=
  accumMono (openIntervalAccum (a := a) (b := c+1) (by linarith)
    ⟨ha,by linarith⟩) fun _ hx => hx.1

theorem example_4_1_3_a :
    (∀ c ∈ Icc (0:ℝ) 1, Accum (Ioo 0 1) c) ∧
    0 ∉ Ioo (0:ℝ) 1 ∧ 1 ∉ Ioo (0:ℝ) 1 :=
  ⟨fun _ => openIntervalAccum zero_lt_one, by simp, by simp⟩

theorem finiteNear {U : Set ℝ} (hU : U ∈ 𝓝 c) (h : (U ∩ A).Finite) : ¬ Accum A c := by
  intro hc
  apply example_4_1_3_b h c
  rw [Accum,accPt_iff_nhds]
  intro V hV
  obtain ⟨y,⟨⟨hv,hu⟩,ha⟩,hn⟩ := accPt_iff_nhds.mp hc _ (inter_mem hV hU)
  exact ⟨y,⟨hv,hu,ha⟩,hn⟩

theorem example_4_1_3_c :
    (((↑) : ℕ → ℝ) '' Ici 1).Infinite ∧ ∀ c, ¬ Accum (((↑) : ℕ → ℝ) '' Ici 1) c := by
  refine ⟨(Ici_infinite (1 : ℕ)).image Nat.cast_injective.injOn, fun c => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt c
  apply finiteNear (gt_mem_nhds hN)
  apply ((finite_Iio N).image ((↑) : ℕ → ℝ)).subset
  rintro _ ⟨hx,n,_,rfl⟩
  exact ⟨n,Nat.cast_lt.mp (show (n:ℝ) < N from hx),rfl⟩

abbrev reciprocal : SeqR := fun n => 1/(n:ℝ)
theorem reciprocalPath : PathTo (Ioi 0) 0 reciprocal := by
  refine ⟨tendsto_one_div_atTop_nhds_zero_nat, fun n hn => ?_⟩
  have h : 0 < reciprocal n := by unfold reciprocal; positivity
  exact ⟨h,h.ne'⟩

theorem example_4_1_3_d : (∀ c, Accum (reciprocal '' Ici 1) c ↔ c = 0) ∧
    ∀ c ∈ reciprocal '' Ici 1, ¬ Accum (reciprocal '' Ici 1) c := by
  have E (c : ℝ) : Accum (reciprocal '' Ici 1) c ↔ c = 0 := by
    constructor
    · intro hc
      by_contra hn
      obtain ⟨U,V,hU,hV,hd⟩ := t2_separation_nhds hn
      obtain ⟨N,hN⟩ := eventually_atTop.mp (reciprocalPath.1.eventually hV)
      refine finiteNear hU (A := reciprocal '' Ici 1) ?_ hc
      apply ((finite_Iio N).image reciprocal).subset
      rintro _ ⟨hx,n,_,rfl⟩
      exact ⟨n,lt_of_not_ge fun h => disjoint_left.mp hd hx (hN n h),rfl⟩
    · rintro rfl
      exact theorem_4_1_2.mpr ⟨reciprocal,reciprocalPath.1,fun n hn =>
        ⟨⟨n,hn,rfl⟩,(reciprocalPath.2 n hn).2⟩⟩
  refine ⟨E,?_⟩
  rintro _ ⟨n,hn,rfl⟩ h
  exact (reciprocalPath.2 n hn).2 ((E _).mp h)

theorem example_4_1_3_e (hc : c ∈ Icc (0:ℝ) 1) :
    Accum (Icc (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) c := by
  apply intervalAccum zero_lt_one hc
  intro a b ha e hb
  obtain ⟨q,hl,hr⟩ := Chapter02.theorem_2_4_8 a b e
  exact ⟨q,⟨⟨ha.trans hl.le,hr.le.trans hb⟩,⟨q,rfl⟩⟩,hl,hr⟩

abbrev SuccessiveValues := @p108_l47
abbrev ClusterRadius := @definition_4_1_1
abbrev ClusterIntervals := @p109_l55
abbrev ClusterIgnoresCenter := @p109_l59
abbrev IsolatedPair := @p109_l63
abbrev ClusterSequence := @theorem_4_1_2
abbrev OpenUnitClusters := @example_4_1_3_a
abbrev FiniteHasNoClusters := @example_4_1_3_b
abbrev PositiveNaturalsDiscrete := @example_4_1_3_c
abbrev ReciprocalClusters := @example_4_1_3_d
abbrev RationalUnitClusters := @example_4_1_3_e

end
end Bartle.RealAnalysis.Chapter04
