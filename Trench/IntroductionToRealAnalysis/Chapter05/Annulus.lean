import Trench.IntroductionToRealAnalysis.Chapter05.Regions
import Trench.IntroductionToRealAnalysis.Chapter05.Profiles

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Metric Filter
open scoped Topology

def gapSet : Set (E 2) := {x | ‖x‖ ≤ 1 ∨ 2 ≤ ‖x‖}
def spoke (t : ℝ) : E 2 := !₂[0,t]

theorem spokeNorm (t : ℝ) : ‖spoke t‖ = |t| :=
  lengthOfSquare (abs_nonneg _) (by simp [spoke,Fin.sum_univ_two])

private theorem outer (I : Set ℝ) (p : ∀ t ∈ I, 0 ≤ t) (q : IsPreconnected I)
    (m : 3 ∈ I) : IsPreconnected {x : E 2 | ‖x‖ ∈ I} := by
  have c : Continuous spoke := by
    rw [continuous_piLp]; intro i; fin_cases i <;> simp [spoke] <;> fun_prop
  have a : 1 < Module.rank ℝ (E 2) := by
    rw [← Module.finrank_eq_rank]; simp [E,p291_l19]
  apply isPreconnected_of_forall (spoke 3)
  intro x hx
  have l : spoke ‖x‖ ∈ sphere (0:E 2) ‖x‖ := by simp [mem_sphere,spokeNorm]
  refine ⟨spoke '' I ∪ sphere 0 ‖x‖,?_,Or.inl (mem_image_of_mem _ m),
    Or.inr (by simp [mem_sphere]),(q.image spoke c.continuousOn).union (spoke ‖x‖)
      (mem_image_of_mem _ hx) l (isPreconnected_sphere a _ _)⟩
  rintro y (⟨t,ht,rfl⟩|h)
  · change ‖spoke t‖ ∈ I; rwa [spokeNorm,abs_of_nonneg (p t ht)]
  · change ‖y‖ ∈ I; simpa [show ‖y‖ = ‖x‖ by simpa [mem_sphere] using h] using
      (show ‖x‖ ∈ I from hx)

theorem p307_l26 : ¬IsPreconnected gapSet ∧ ¬definition_5_1_21 gapSet := by
  have a : ¬IsPreconnected gapSet := by
    intro h
    obtain ⟨x,hx,e⟩ := h.intermediate_value
      (show (0:E 2) ∈ gapSet by simp [gapSet])
      (show spoke 3 ∈ gapSet by norm_num [gapSet,spokeNorm])
      continuous_norm.continuousOn (show (3/2:ℝ) ∈ Icc ‖(0:E 2)‖ ‖spoke 3‖ by
        norm_num [spokeNorm])
    rcases hx with hx|hx <;> linarith
  exact ⟨a,fun h => a (exercise_5_1_30 h)⟩

theorem p307_l33 :
    let S := gapSet ∪ spoke '' Icc 1 2
    IsPreconnected S ∧ ¬definition_5_1_21 S := by
  intro S
  have c : Continuous spoke := by
    rw [continuous_piLp]; intro i; fin_cases i <;> simp [spoke] <;> fun_prop
  have d : IsPreconnected {x : E 2 | ‖x‖ ≤ 1} := by
    simpa [closedBall] using (isPreconnected_closedBall (x := (0:E 2)) (r := 1))
  have o : IsPreconnected {x : E 2 | 2 ≤ ‖x‖} :=
    outer (Ici 2) (fun _ h => le_trans (by norm_num) h) isPreconnected_Ici (by norm_num)
  constructor
  · have a := d.union (spoke 1) (by simp [spokeNorm])
      (mem_image_of_mem spoke (left_mem_Icc.mpr (by norm_num : (1:ℝ) ≤ 2))) (isPreconnected_Icc.image _ c.continuousOn)
    have b := a.union (spoke 2) (Or.inr (mem_image_of_mem spoke (right_mem_Icc.mpr (by norm_num))))
      (by norm_num [spokeNorm]) o
    rw [union_right_comm] at b; exact b
  · intro r
    have sb : interior S ⊆ gapSet := by
      intro x hx
      by_contra h
      have u : 1 < ‖x‖ ∧ ‖x‖ < 2 := by simpa [gapSet] using h
      have w := (interior_subset hx).resolve_left h
      obtain ⟨s,_,rfl⟩ := w
      let g := fun t : ℝ => (!₂[t,s] : E 2)
      have l : Tendsto g (𝓝[>] 0) (𝓝 (spoke s)) := by
        have t : Continuous g := by
          rw [continuous_piLp]; intro i; fin_cases i <;> simp [g] <;> fun_prop
        exact (t.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t,ht,mem,lo,hi⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
        ((l.eventually (mem_interior_iff_mem_nhds.mp hx)).and
          ((l.norm.eventually (lt_mem_nhds u.1)).and (l.norm.eventually (gt_mem_nhds u.2))))).exists
      rcases mem with (e|e)|⟨v,_,e⟩
      · exact lo.not_ge e
      · exact hi.not_ge e
      · exact (show 0 < t from ht).ne (congrArg (fun y : E 2 => y 0) e)
    have closed : IsClosed gapSet :=
      (isClosed_le continuous_norm continuous_const).union (isClosed_le continuous_const continuous_norm)
    have e := closure_minimal sb closed ((p307_l22 r).2
      (show spoke (3/2) ∈ S from Or.inr (mem_image_of_mem _ (by norm_num))))
    norm_num [gapSet,spokeNorm] at e

theorem p307_l40 {S : Set (E 2)}
    (l : gapSet ∪ {x : E 2 | 0 < x 0 ∧ 0 < x 1} ⊆ S)
    (r : S ⊆ gapSet ∪ {x : E 2 | 0 ≤ x 0 ∧ 0 ≤ x 1}) : definition_5_1_21 S := by
  let Q := {x : E 2 | 0 < x 0 ∧ 0 < x 1}
  let H := {x : E 2 | 2 < ‖x‖}
  let U := ball (0:E 2) 1 ∪ Q ∪ H
  have o : IsOpen U := (isOpen_ball.union
    ((isOpen_lt continuous_const (coord 0)).inter (isOpen_lt continuous_const (coord 1)))).union
      (isOpen_lt continuous_const continuous_norm)
  have a : Convex ℝ Q := by
    intro x hx y hy s t hs ht e
    have p (i : Fin 2) (u : 0 < x i) (v : 0 < y i) : 0 < (s • x+t • y) i := by
      change 0 < s*x i+t*y i
      rcases hs.eq_or_lt with rfl|h
      · simp at e; simpa [e]
      · positivity
    exact ⟨p 0 hx.1 hy.1,p 1 hx.2 hy.2⟩
  have b := (isPreconnected_ball (x := (0:E 2)) (r := 1)).union !₂[1/4,1/4]
    (by rw [mem_ball,dist_zero_right]; nlinarith [show ‖(!₂[1/4,1/4]:E 2)‖^2 = 1/8 by norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]]) (by norm_num [Q]) a.isPreconnected
  have c : IsPreconnected U := b.union !₂[3,3] (Or.inr (by norm_num [Q]))
    (by change 2 < ‖(!₂[3,3]:E 2)‖; nlinarith [norm_nonneg (!₂[3,3]:E 2),
      show ‖(!₂[3,3]:E 2)‖^2 = 18 by norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]])
    (outer (Ioi 2) (fun _ h => le_trans (by norm_num) (le_of_lt h)) isPreconnected_Ioi (by norm_num))
  refine ⟨U,o,c,?_,r.trans ?_⟩
  · rintro x ((p|p)|p)
    · exact l (Or.inl (Or.inl (le_of_lt (by simpa [mem_ball] using p))))
    · exact l (Or.inr p)
    · exact l (Or.inl (Or.inr (le_of_lt p)))
  · rintro x ((p|p)|p)
    · apply closure_mono (show ball (0:E 2) 1 ⊆ U from fun _ h => Or.inl (Or.inl h))
      simpa [closure_ball _ one_ne_zero,mem_closedBall] using p
    · have e : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
        simpa using ((show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Ioi 1))
      apply mem_closure_of_tendsto e
      filter_upwards [self_mem_nhdsWithin] with t ht
      right; change 2 < ‖t • x‖
      have q : 1 < t := ht
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]; nlinarith
    · have e : Tendsto (fun t : ℝ => x+t • (!₂[1,1]:E 2)) (𝓝[>] 0) (𝓝 x) := by
        simpa using ((show Continuous (fun t : ℝ => x+t • (!₂[1,1]:E 2)) by fun_prop).tendsto
          0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      apply mem_closure_of_tendsto e
      filter_upwards [self_mem_nhdsWithin] with t ht
      left; right; simp [Q]; exact ⟨add_pos_of_nonneg_of_pos p.1 ht,add_pos_of_nonneg_of_pos p.2 ht⟩

abbrev MissingOpenAnnulus := @p307_l26 -- 307:26-33
abbrev AThinConnectorHasNoOpenCore := @p307_l33 -- 307:33-40
abbrev WideningTheConnectorToAQuadrant := @p307_l40 -- 307:40-45

end Trench.IntroductionToRealAnalysis.Chapter05
