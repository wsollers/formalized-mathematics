import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.HolomorphicHull
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter Complex
open scoped Topology

theorem exercise_2_6_2_convexity {D : Set (Space 1)} (d : Chapter00.p006_l08 D) :
    p098_l96 D := by
  refine ⟨d,fun K k => ⟨hull_bound_norm k,fun z hz => ?_⟩⟩
  by_contra hn
  let f (w : Space 1) := w 0 - z 0
  have ne (w) (hw : w ∈ D) : f w ≠ 0 := by
    intro h
    have e : w = z := by
      funext i
      rw [Subsingleton.elim i (0:Fin 1)]
      exact sub_eq_zero.mp h
    exact hn (e ▸ hw)
  have df : Differentiable ℂ f := by unfold f; fun_prop
  have dg := df.differentiableOn.inv ne
  obtain ⟨M,b⟩ := k.1.exists_bound_of_continuousOn (dg.continuousOn.mono k.2)
  have sub : definition_2_6_1 D K ⊆ {w | 1 ≤ M * ‖f w‖} := by
    intro w hw
    have t := mul_le_mul_of_nonneg_right (hw.2 _ dg M
      (fun _ h => b _ (subset_closure h))) (norm_nonneg (f w))
    change 1 ≤ M * ‖f w‖
    rwa [Pi.inv_apply,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne w hw.1))] at t
  have e : 1 ≤ M * ‖f z‖ := closure_minimal sub
    (isClosed_le continuous_const (continuous_const.mul df.continuous.norm)) hz
  simp [f] at e
  exact not_le_of_gt zero_lt_one e
abbrev PlaneHolomorphicConvexity := @exercise_2_6_2_convexity

variable {n : ℕ}

def p099_l44 (K : Set (Space n)) :=
  {x | ∀ (c : MultiIndex n → ℂ) (S : Finset (MultiIndex n)) (M : ℝ),
    (∀ y ∈ K, ‖∑ α ∈ S, p019_l30 c 0 y α‖ ≤ M) → ‖∑ α ∈ S, p019_l30 c 0 x α‖ ≤ M}
abbrev PolynomialHull := @p099_l44

theorem exercise_2_6_9 {K : Set (Space n)} (k : p090_l48 K univ) :
    p099_l44 K = definition_2_6_1 univ K := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨mem_univ _,fun f df M b => ?_⟩
    let H := insert x (closure K)
    obtain ⟨R,hR⟩ := (k.1.insert x).exists_bound_of_continuousOn continuous_id.continuousOn
    let w : Space n := fun _ => (|R|:ℝ)
    let r : Radius n := ⟨fun _ => |R|+1,fun _ => by positivity⟩
    have wnorm (i) : ‖w i‖ = |R| := by simp [w]
    have h (y) (hy : y ∈ H) (i) : ‖y i‖ ≤ ‖w i‖ := by
      rw [wnorm i]
      exact (norm_le_pi_norm y i).trans ((hR _ hy).trans (le_abs_self R))
    have hw : w ∈ definition_1_1_1 0 r := fun i => by
      rw [mem_ball,Pi.zero_apply,dist_zero_right,wnorm i]; exact lt_add_one _
    have hs : H ⊆ definition_1_1_1 0 r := fun y hy i => by
      rw [mem_ball,Pi.zero_apply,dist_zero_right]; exact (h y hy i).trans_lt
        (by rw [wnorm i]; exact lt_add_one _)
    let c := p022_l31 f 0
    let t (α : MultiIndex n) (y : Space n) := p019_l30 c 0 y α
    have sum := (theorem_1_2_1 (a := 0) (r := r) (df.continuousOn.mono (subset_univ _))
      (of_joint (box_open _ _) (df.mono (subset_univ _)))).1
    have conv : TendstoUniformlyOn (fun S : Finset (MultiIndex n) => fun y =>
        ∑ α ∈ S, t α y) (fun y => ∑' α, t α y) atTop H := by
      apply tendstoUniformlyOn_tsum (sum _ hw).summable.norm
      intro α y hy
      simp only [t,p019_l30,sub_zero,norm_mul]
      exact mul_le_mul_of_nonneg_left (dominates y w (h y hy) α) (norm_nonneg _)
    by_contra! bad
    let ε := (‖f x‖ - M)/3
    have he : 0 < ε := by unfold ε; linarith
    obtain ⟨S,s⟩ := (Metric.tendstoUniformlyOn_iff.mp conv ε he).exists
    let P (y) := ∑ α ∈ S, t α y
    have close (y) (hy : y ∈ H) : |‖f y‖ - ‖P y‖| < ε := by
      have l : dist (∑' α, t α y) (P y) < ε := s y hy
      have eq : (∑' α, t α y) = f y := (sum _ (hs hy)).tsum_eq
      rw [eq,dist_eq_norm] at l
      exact (abs_norm_sub_norm_le _ _).trans_lt l
    have mx : ‖P x‖ ≤ M + ε := hx c S _ (fun y hy => by
      have q := abs_lt.mp (close y (mem_insert_of_mem _ (subset_closure hy)))
      change ‖P y‖ ≤ _
      linarith [b y hy])
    have q := abs_lt.mp (close x (mem_insert _ _))
    unfold ε at q mx
    linarith
  · intro x hx c S M b
    exact hx.2 (fun y => ∑ α ∈ S, p019_l30 c 0 y α)
      (by apply Differentiable.differentiableOn; unfold p019_l30 p018_l35; fun_prop) M b
abbrev PolynomialEqualsEntireHull := @exercise_2_6_9

theorem exercise_2_6_12_c (hn : 2 ≤ n) :
    ∃ D : Set (Space n), p098_l96 D ∧ ¬ Bornology.IsBounded D ∧ ¬ IsConnected Dᶜ := by
  let i : Fin n := ⟨0,by omega⟩
  let L : Space n →L[ℝ] ℝ := reCLM.comp ((ContinuousLinearMap.proj i :
    Space n →L[ℂ] ℂ).restrictScalars ℝ)
  let D := {z | -1 < L z ∧ L z < 1}
  have c : Convex ℝ D := (convex_Ioo (-1:ℝ) 1).linear_preimage L.toLinearMap
  have o : IsOpen D := isOpen_Ioo.preimage L.continuous
  have p : (0 : Space n) ∈ D := by simp [D]
  refine ⟨D,exercise_2_6_5 ⟨o,c.isConnected ⟨0,p⟩⟩ c,?_,?_⟩
  · intro b
    obtain ⟨M,h⟩ := b.exists_norm_le
    let z : Space n := fun _ => (↑(|M| + 1) : ℂ) * I
    have m : z ∈ D := by simp [D,L,z]
    have q := (norm_le_pi_norm z i).trans (h z m)
    simp only [z,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < |M| + 1 by positivity)] at q
    linarith [le_abs_self M]
  · intro b
    obtain ⟨x,_,hx,hy⟩ := b.isPreconnected {z | L z < 0} {z | 0 < L z}
      (isOpen_lt L.continuous continuous_const) (isOpen_lt continuous_const L.continuous)
      (fun z hz => lt_or_gt_of_ne (show L z ≠ 0 from fun e => hz (by simp [D,e])))
      ⟨fun _ => -1,by simp [D,L],by simp [L]⟩ ⟨fun _ => 1,by simp [D,L],by simp [L]⟩
    exact (show L x < 0 from hx).not_ge (show 0 < L x from hy).le
abbrev SlabDisconnectedComplement := @exercise_2_6_12_c

def p100_l07 (U : Set (Space n)) :=
  let δ := fun z => infDist (euclid n z) (euclid n '' frontier U)
  ∀ K, p090_l48 K U → ∀ r : ℝ, (∀ z ∈ K, r ≤ δ z) ↔
    ∀ z ∈ definition_2_6_1 U K, r ≤ δ z
abbrev HullPreservesBoundaryDistance := @p100_l07

theorem theorem_2_6_3_ii_iii {U : Set (Space n)} (d : Chapter00.p006_l08 U)
    (u : U ≠ univ) (h : p100_l07 U) : p098_l96 U := by
  let B := euclid n '' frontier U
  have c : IsClosed B := (euclid n).toHomeomorph.isClosedMap _ isClosed_frontier
  obtain ⟨x,hx⟩ := d.2.nonempty
  obtain ⟨y,hy,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx u
  have ne : B.Nonempty := ⟨_,mem_image_of_mem _ hy⟩
  let δ := fun z => infDist (euclid n z) B
  have cd : Continuous δ := (continuous_infDist_pt B).comp (euclid n).continuous
  refine ⟨d,fun K k => ⟨hull_bound_norm k,fun z hz => ?_⟩⟩
  obtain ⟨w,hw,m⟩ := k.1.exists_isMinOn (hull_nonempty hz) cd.continuousOn
  have p : 0 < δ w := by
    apply (c.notMem_iff_infDist_pos ne).mp
    rintro ⟨a,ha,e⟩
    have eq := (euclid n).injective e
    subst a
    exact ha.2 (by rw [d.1.interior_eq]; exact k.2 hw)
  have b : definition_2_6_1 U K ⊆ {a | δ w ≤ δ a} :=
    fun _ ha => (h K k _).mp (fun _ ht => m (subset_closure ht)) _ ha
  have l : δ w ≤ δ z := closure_minimal b (isClosed_le continuous_const cd) hz
  by_contra hn
  have f : z ∈ frontier U := by
    rw [frontier,d.1.interior_eq]
    exact ⟨closure_mono (show definition_2_6_1 U K ⊆ U from fun _ ht => ht.1) hz,hn⟩
  exact (p.trans_le l).ne' (infDist_zero_of_mem (mem_image_of_mem _ f))
abbrev DistanceImpliesHullCompactness := @theorem_2_6_3_ii_iii

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
