import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Integration
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ImproperHolder
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ImproperParts

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06

theorem helper_dominated_exchange {l : Filter ℝ} [l.NeBot] {S : Set ℝ} (hs : S ∈ l)
    {u : ℕ → ℝ → ℂ} {v : ℝ → ℂ} {g : ℝ → ℝ} {L : ℝ}
    (T : Tendsto g l (𝓝 L)) (P : ∀ t ∈ S, Tendsto (fun n => u n t) atTop (𝓝 (v t)))
    (B : ∀ n, ∀ x ∈ S, ∀ y ∈ S, dist (u n x) (u n y) ≤ dist (g x) (g y)) :
    ∃ (w : ℕ → ℂ) (z : ℂ), (∀ n, Tendsto (u n) l (𝓝 (w n))) ∧
      Tendsto v l (𝓝 z) ∧ Tendsto w atTop (𝓝 z) := by
  choose w W using fun n => helper_dominated_limit hs T (B n)
  obtain ⟨z,Z⟩ := helper_dominated_limit (z := v) hs T (fun x hx y hy =>
    le_of_tendsto ((P x hx).dist (P y hy)) (Eventually.of_forall fun n => B n x hx y hy))
  refine ⟨w,z,W,Z,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have p : 0 < ε/3 := by positivity
  obtain ⟨x,hx,h,k⟩ := ((show ∀ᶠ t in l, t ∈ S from hs).and
    ((Metric.tendsto_nhds.mp T _ p).and (Metric.tendsto_nhds.mp Z _ p))).exists
  filter_upwards [Metric.tendsto_nhds.mp (P x hx) _ p] with n hn
  have E : dist (u n x) (w n) ≤ dist (g x) L :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (W n)) (tendsto_const_nhds.dist T)
      (eventually_of_mem hs (B n x hx))
  linarith [dist_triangle_left (w n) z (u n x),dist_triangle (u n x) (v x) z]
noncomputable abbrev DominatedIncrementExchange := @helper_dominated_exchange

variable {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {g : ℝ → ℝ}

theorem helper_tail_bound (H : ComplexIntegrable f id a b) (K : RiemannIntegrable g a b)
    (B : ∀ t ∈ Icc a b, ‖f t‖ ≤ g t) :
    ‖ComplexIntegral f id a b‖ ≤ RiemannIntegral g a b :=
  (helper_complex_norm H).2.trans (theorem_6_12_b (helper_complex_norm H).1 K B)
noncomputable abbrev DominatedTruncationBound := @helper_tail_bound

theorem exercise_7_12 {L R : ℝ}
    (H : ∀ n, ∀ a b : ℝ, 0 < a → a ≤ b → ComplexIntegrable (u n) id a b)
    (B : ∀ n, ∀ t : ℝ, 0 < t → ‖u n t‖ ≤ g t)
    (T : ∀ K ⊆ Ioi (0:ℝ), IsCompact K → TendstoUniformlyOn u f atTop K)
    (G : HasImproperIntegralAtZero g L) (J : HasImproperIntegralAtInfinity g 1 R) :
    (∀ a b : ℝ, 0 < a → a ≤ b → ComplexIntegrable f id a b) ∧
    ∃ (v w : ℕ → ℂ) (z y : ℂ),
      (∀ n, Tendsto (fun t => ComplexIntegral (u n) id t 1) (𝓝[>] 0) (𝓝 (v n))) ∧
      (∀ n, Tendsto (fun t => ComplexIntegral (u n) id 1 t) atTop (𝓝 (w n))) ∧
      Tendsto (fun t => ComplexIntegral f id t 1) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun t => ComplexIntegral f id 1 t) atTop (𝓝 y) ∧
      Tendsto (fun n => v n+w n) atTop (𝓝 (z+y)) := by
  have P (a b : ℝ) (p : 0 < a) (q : a ≤ b) :=
    theorem_7_16 (fun n => H n a b p q) (T (Icc a b) (fun t ht => p.trans_le ht.1) isCompact_Icc)
  have A (n) (x y : ℝ) (p : 0 < x) (q : x ≤ y) (r : y ≤ 1) :
      dist (ComplexIntegral (u n) id x 1) (ComplexIntegral (u n) id y 1) ≤
      dist (RiemannIntegral g x 1) (RiemannIntegral g y 1) := by
    obtain ⟨K,_,E⟩ := helper_complex_split (H n x 1 p (q.trans r)) q r
    obtain ⟨M,_,D⟩ := theorem_6_12_c (G.1 x ⟨p,q.trans r⟩) q r
    rw [dist_eq_norm,← E,add_sub_cancel_right,Real.dist_eq]
    change _ ≤ |RSIntegral g id x 1-RSIntegral g id y 1|
    rw [← D,add_sub_cancel_right]
    exact (helper_tail_bound K M (fun t ht => B n t (p.trans_le ht.1))).trans (le_abs_self _)
  have D (n) (x y : ℝ) (p : 1 ≤ x) (q : x ≤ y) :
      dist (ComplexIntegral (u n) id 1 y) (ComplexIntegral (u n) id 1 x) ≤
      dist (RiemannIntegral g 1 y) (RiemannIntegral g 1 x) := by
    obtain ⟨_,K,E⟩ := helper_complex_split (H n 1 y zero_lt_one (p.trans q)) p q
    obtain ⟨_,M,F⟩ := theorem_6_12_c (J.1 y (p.trans q)) p q
    rw [dist_eq_norm,← E,add_sub_cancel_left,Real.dist_eq]
    change _ ≤ |RSIntegral g id 1 y-RSIntegral g id 1 x|
    rw [← F,add_sub_cancel_left]
    exact (helper_tail_bound K M (fun t ht => B n t (zero_lt_one.trans_le (p.trans ht.1)))).trans (le_abs_self _)
  obtain ⟨v,z,U,V,W⟩ := helper_dominated_exchange (u := fun n t => ComplexIntegral (u n) id t 1)
    (v := fun t => ComplexIntegral f id t 1) (Ioc_mem_nhdsGT zero_lt_one) G.2
    (fun t ht => (P t 1 ht.1 ht.2).2) (by
      intro n x hx y hy
      rcases le_total x y with l|l
      · exact A n x y hx.1 l hy.2
      rw [dist_comm,dist_comm (RiemannIntegral _ _ _)]
      exact A n y x hy.1 l hx.2)
  obtain ⟨w,y,I,K,M⟩ := helper_dominated_exchange (u := fun n t => ComplexIntegral (u n) id 1 t)
    (v := fun t => ComplexIntegral f id 1 t) (Ici_mem_atTop 1) J.2
    (fun t ht => (P 1 t zero_lt_one ht).2) (by
      intro n x hx y hy
      rcases le_total y x with l|l
      · exact D n y x hy l
      rw [dist_comm,dist_comm (RiemannIntegral _ _ _)]
      exact D n x y hx l)
  exact ⟨fun a b p q => (P a b p q).1,v,w,z,y,U,I,V,K,W.add M⟩
noncomputable abbrev ImproperDominatedLimit := @exercise_7_12

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
