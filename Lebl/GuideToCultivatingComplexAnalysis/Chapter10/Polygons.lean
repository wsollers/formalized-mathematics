import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Chains

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Chapter03
open scoped Topology
variable {s t : Time} {γ σ : Trace} {ε : ℝ}

def chord (s t : Time) (a b : ℂ) (x : Time) :=
  Edge a b ((x.val-s.val)/(t.val-s.val))

-- A finite partition with its actual affine parametrizations, not just a polygonal image.
inductive BrokenLine : Trace → Time → Prop
  | start (γ : Trace) : BrokenLine γ 0
  | step {γ σ : Trace} {s t : Time} : BrokenLine γ s → s < t →
      EqOn σ γ (Iic s) → σ s ≠ σ t →
      EqOn σ (chord s t (σ s) (σ t)) (Icc s t) → BrokenLine σ t

lemma addChord (k : BrokenLine σ s) (l : s < t) {B : Set ℂ} (c : Convex ℝ B)
    (a : σ s ∈ B) {b : ℂ} (h : b ∈ B) (n : σ s ≠ b) :
    ∃ ρ : Trace, BrokenLine ρ t ∧ EqOn ρ σ (Iic s) ∧ ρ t = b ∧ MapsTo ρ (Icc s t) B := by
  have d : 0 < t.val-s.val := sub_pos.mpr l
  have E : chord s t (σ s) b s = σ s := by simp [chord,Edge,definition_3_1_12]
  let ρ : Trace := ⟨fun x => if x ≤ s then σ x else chord s t (σ s) b x,
    Continuous.if_le σ.continuous (by unfold chord Edge definition_3_1_12; fun_prop)
      continuous_id continuous_const (fun x e => by subst x; exact E.symm)⟩
  have J : EqOn ρ σ (Iic s) := fun _ hx => if_pos hx
  have A : EqOn ρ (chord s t (σ s) b) (Icc s t) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|p
    · exact (J (mem_Iic.mpr le_rfl)).trans E.symm
    exact if_neg p.not_ge
  have R : ρ t = b := by
    rw [A (right_mem_Icc.mpr l.le)]
    simp [chord,Edge,definition_3_1_12,d.ne']
  refine ⟨ρ,.step k l J (by rw [J (mem_Iic.mpr le_rfl),R]; exact n)
    (by rw [J (mem_Iic.mpr le_rfl),R]; exact A),J,R,?_⟩
  intro x hx
  rw [A hx]
  exact c.segment_subset a h (edgeMem ⟨div_nonneg (sub_nonneg.mpr hx.1) d.le,
    (div_le_one d).mpr (sub_le_sub_right (show x.val ≤ t.val from hx.2) _)⟩)

theorem p225_l28 (γ : Trace) (e : 0 < ε) :
    ∃ σ : Trace, BrokenLine σ 1 ∧ σ 0 = γ 0 ∧ σ 1 = γ 1 ∧ ∀ x, dist (σ x) (γ x) < ε := by
  let P := fun t => ∃ σ : Trace, BrokenLine σ t ∧ σ 0 = γ 0 ∧ σ t = γ t ∧
    ∀ x ≤ t, dist (σ x) (γ x) < ε
  have H : P 1 := by
    apply partitionInduction (P := P) (V := fun z => γ ⁻¹' ball z (ε/2))
      (fun _ => isOpen_ball.preimage γ.continuous)
      (fun x => ⟨γ x,mem_ball_self (half_pos e)⟩)
      ⟨γ,.start _,rfl,rfl,fun x _ => by simpa using e⟩
    rintro s t z l j ⟨σ,k,i,y,r⟩
    have c := convex_ball z (ε/2)
    have a : σ s ∈ ball z (ε/2) := by rw [y]; exact j (left_mem_Icc.mpr l.le)
    have b : γ t ∈ ball z (ε/2) := j (right_mem_Icc.mpr l.le)
    obtain ⟨ρ,v,m,u,w⟩ : ∃ ρ : Trace, BrokenLine ρ t ∧ EqOn ρ σ (Iic s) ∧
        ρ t = γ t ∧ MapsTo ρ (Icc s t) (ball z (ε/2)) := by
      by_cases n : σ s = γ t
      · obtain ⟨p,hp,q⟩ := (((isOpen_ball.eventually_mem a).filter_mono
          (nhdsWithin_le_nhds : 𝓝[≠] (σ s) ≤ 𝓝 (σ s))).and self_mem_nhdsWithin).exists
        obtain ⟨u,l₁,l₂⟩ := exists_between l
        obtain ⟨A,d,f,g,H⟩ := addChord k l₁ c a hp (Ne.symm q)
        obtain ⟨R,D,F,G,J⟩ := addChord d l₂ c (g.symm ▸ hp) b (by rw [g,← n]; exact q)
        refine ⟨R,D,(F.mono (Iic_subset_Iic.mpr l₁.le)).trans f,G,?_⟩
        intro x hx
        rcases le_total x u with o|o
        · rw [F o]; exact H ⟨hx.1,o⟩
        exact J ⟨o,hx.2⟩
      exact addChord k l c a b n
    refine ⟨ρ,v,(m (mem_Iic.mpr bot_le)).trans i,u,fun x hx => ?_⟩
    rcases le_total x s with o|o
    · rw [m o]; exact r x o
    have X : x ∈ Icc s t := ⟨o,hx⟩
    linarith [dist_triangle_right (ρ x) (γ x) z,mem_ball.mp (w X),
      mem_ball.mp (show γ x ∈ ball z (ε/2) from j X)]
  obtain ⟨σ,k,i,y,r⟩ := H
  exact ⟨σ,k,i,y,fun x => r x le_top⟩
abbrev FixedEndpointPolygonalApproximation := @p225_l28

theorem p225_l29 (h : BrokenLine γ t) (a : 0 < t) :
    RegularPath (IccExtend zero_le_one γ) 0 t.val := by
  induction h with
  | start => exact (lt_irrefl _ a).elim
  | @step γ σ s t h l j n q ih =>
    have b : 0 < t.val - s.val := sub_pos.mpr l
    let A (x : ℝ) := (x-s.val)/(t.val-s.val)
    have k : Pieces true (IccExtend zero_le_one σ) s.val t.val := by
      have D : Pieces true (Edge (σ s) (σ t) ∘ A) s.val t.val :=
        .arc l (fun _ => (1/(t.val-s.val)) • (σ t - σ s))
          (by unfold A Edge definition_3_1_12; fun_prop) continuousOn_const
          (fun x _ => (edgeD _ _ (A x)).scomp x
            (((hasDerivAt_id' x).sub_const s.val).div_const _))
          (fun _ _ _ => smul_ne_zero (div_ne_zero one_ne_zero b.ne') (sub_ne_zero.mpr n.symm))
      apply D.congr
      intro x hx
      have u : x ∈ Icc (0:ℝ) 1 := ⟨s.2.1.trans hx.1,hx.2.trans t.2.2⟩
      rw [IccExtend_of_mem _ _ u]
      exact (q (show (⟨x,u⟩ : Time) ∈ Icc s t from hx)).symm
    rcases (show 0 ≤ s from bot_le).eq_or_lt with e|e
    · subst s; exact k
    refine Pieces.join ((ih e).congr ?_) k
    intro x hx
    have u : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans s.2.2⟩
    rw [IccExtend_of_mem _ _ u,IccExtend_of_mem _ _ u]
    exact (j (show (⟨x,u⟩ : Time) ∈ Iic s from hx.2)).symm
abbrev PolygonalPathsArePiecewiseRegular := @p225_l29

theorem exercise_10_2_5 {W : Set ℂ} {f : ℂ → ℂ} {F : Family}
    (w : W ∈ 𝓝 (γ 0)) (h : Continues W f γ F) (e : 0 < ε) :
    ∃ σ : Trace, BrokenLine σ 1 ∧ σ 0 = γ 0 ∧ σ 1 = γ 1 ∧
      (∀ x, dist (σ x) (γ x) < ε) ∧
      ∃ G, Continues W f σ G ∧ G 1 =ᶠ[𝓝 (γ 1)] F 1 ∧ ContinuedValue σ G 1 = ContinuedValue γ F 1 := by
  obtain ⟨δ,b,k⟩ := proposition_10_2_4 w h
  obtain ⟨σ,a,p,q,r⟩ := p225_l28 γ (lt_min e b)
  exact ⟨σ,a,p,q,fun x => (lt_min_iff.mp (r x)).1,k σ p q (fun x => (lt_min_iff.mp (r x)).2)⟩
abbrev PolygonalContinuation := @exercise_10_2_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
