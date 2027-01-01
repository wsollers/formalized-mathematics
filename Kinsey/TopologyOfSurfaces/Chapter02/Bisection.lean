import Kinsey.TopologyOfSurfaces.Chapter02.Areas

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric Bornology MeasureTheory
noncomputable section

theorem p041_l09 (B : Set ℂ) (p : CutLine) :
    ℝ ∙ (-(p.1 : ℂ)) = ℝ ∙ (p.1 : ℂ) ∧
    {z | height (-p) z = 0} = {z | height p z = 0} ∧
    below (-p) = {z | 0 < height p z} ∧
    (area B (-p),area B (- -p)) = Prod.swap (area B p,area B (-p)) ∧
    excess B (-p) = -excess B p := by
  constructor
  · apply le_antisymm
    · exact (Submodule.span_singleton_le_iff_mem ..).mpr
        (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      have h : -(p.1 : ℂ) ∈ ℝ ∙ (-(p.1 : ℂ)) := Submodule.mem_span_singleton_self _
      simpa using (ℝ ∙ (-(p.1 : ℂ))).neg_mem h
  · refine ⟨?_,?_,by simp,by simp [excess,neg_sub]⟩
    · ext z; simp [flipHeight]
    · ext z; simp [below,flipHeight]
abbrev ReversingAnOrientedCut := p041_l09

theorem p041_l16 {B : Set ℂ} (hB : IsBounded B) (s : Circle → ℝ)
    -- both hypotheses added because of Errata Kinsey-013
    (hc : Continuous s) (ho : ∀ u, s (-u) = -s u) :
    Continuous (fun u => excess B (u,s u)) ∧
    (∀ u, excess B (-u,s (-u)) = -excess B (u,s u)) ∧
    ∃ u, bisects B (u,s u) := by
  have h := (p040_l13 hB).2.comp (continuous_id.prodMk hc)
  have e (u : Circle) : excess B (-u,s (-u)) = -excess B (u,s u) := by
    rw [ho]
    change excess B (-(u,s u)) = _
    simp [excess,neg_sub]
  obtain ⟨u,_,hu⟩ := Chapter01.p012_l23 (fun u => excess B (u,s u)) h
  rw [e] at hu
  exact ⟨h,e,u,sub_eq_zero.mp (by linarith : excess B (u,s u) = 0)⟩
abbrev CompatibleBisectorChoice := @p041_l16

theorem p041_l08_counterexample :
    ∃ A B : Set ℂ, IsBounded A ∧ IsBounded B ∧ A ⊆ ball 0 1 ∧ B ⊆ ball 0 1 ∧
      ∃ s : Circle → ℝ, (∀ u, s u ∈ Icc (-1:ℝ) 1 ∧ bisects A (u,s u)) ∧
        ¬ Continuous (fun u => excess B (u,s u)) ∧
        ¬ (∀ u, excess B (-u,s (-u)) = -excess B (u,s u)) := by
  classical
  let B := ball (0 : ℂ) 1
  let s (u : Circle) : ℝ := if u = 1 then -1 else 1
  have hp : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
      (show IsBounded B from isBounded_ball).measure_lt_top.ne
  have e (u : Circle) : excess B (u,s u) =
      if u = 1 then -volume.real B else volume.real B := by
    unfold s
    split
    · exact (p040_l18 (A := B) (R := 1) Subset.rfl u).1
    · exact (p040_l18 (A := B) (R := 1) Subset.rfl u).2
  refine ⟨∅,B,isBounded_empty,isBounded_ball,empty_subset _,Subset.rfl,s,?_,?_,?_⟩
  · intro u
    exact ⟨by unfold s; split <;> norm_num,by simp [bisects,area]⟩
  · intro hc
    obtain ⟨u,hu⟩ := intermediate_value_univ 1 (-1) hc
      (show (0:ℝ) ∈ Icc (excess B (1,s 1)) (excess B (-1,s (-1))) by
        rw [e,e,if_pos rfl,if_neg (Circle.neg_ne_self 1)]
        exact ⟨neg_nonpos.mpr hp.le,hp.le⟩)
    change excess B (u,s u) = 0 at hu
    rw [e] at hu
    split at hu <;> linarith
  · intro h
    let u : Circle := Circle.exp (Real.pi / 2)
    have hu : (u : ℂ) = Complex.I := by
      simp [u,Circle.coe_exp,Complex.exp_pi_div_two_mul_I]
    have hn : u ≠ 1 := by
      intro h'
      have k := congrArg Complex.im hu
      simp [h'] at k
    have hn' : -u ≠ 1 := by
      intro h'
      have k := congrArg (fun z : Circle => (z : ℂ).im) h'
      simp [hu] at k
    have k := h u
    rw [e,e,if_neg hn',if_neg hn] at k
    linarith
abbrev DiscontinuousBisectorChoice := p041_l08_counterexample

-- Retain the entire compact interval of offsets for each direction, not one arbitrary root.
private lemma overlap {R : ℝ} {F G : CutLine → ℝ} (hf : Continuous F) (hg : Continuous G)
    (ho : ∀ p, F (-p) = -F p) (hk : ∀ p, G (-p) = -G p)
    (he : ∀ u, ∃ t ∈ Icc (-R) R, F (u,t) = 0) :
    ∃ u : Circle, ∃ a b : ℝ, F (u,a) = 0 ∧ F (u,b) = 0 ∧ G (u,a) ≤ 0 ∧ 0 ≤ G (u,b) := by
  let K := ((univ : Set Circle) ×ˢ Icc (-R) R) ∩ {p | F p = 0}
  have hc : IsCompact K := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_eq hf continuous_const)
  let L := Prod.fst '' (K ∩ {p | G p ≤ 0})
  let H := Prod.fst '' (K ∩ {p | 0 ≤ G p})
  have hl : IsClosed L :=
    ((hc.inter_right (isClosed_le hg continuous_const)).image continuous_fst).isClosed
  have hh : IsClosed H :=
    ((hc.inter_right (isClosed_le continuous_const hg)).image continuous_fst).isClosed
  have cover : univ ⊆ L ∪ H := by
    intro u _
    obtain ⟨t,ht,e⟩ := he u
    have hm : (u,t) ∈ K := ⟨⟨trivial,ht⟩,e⟩
    exact (le_total (G (u,t)) 0).imp (fun h => ⟨_,⟨hm,h⟩,rfl⟩) (fun h => ⟨_,⟨hm,h⟩,rfl⟩)
  have hn : (univ ∩ L).Nonempty ∧ (univ ∩ H).Nonempty := by
    obtain ⟨t,ht,e⟩ := he 1
    have a : ((1:Circle),t) ∈ K := ⟨⟨trivial,ht⟩,e⟩
    have rev : F (-((1:Circle),t)) = 0 := by rw [ho,e,neg_zero]
    have b : -((1:Circle),t) ∈ K := ⟨⟨trivial,neg_le_neg ht.2,
      by simpa using neg_le_neg ht.1⟩,rev⟩
    rcases le_total (G (1,t)) 0 with h | h
    · have h' : 0 ≤ G (-((1:Circle),t)) := by rw [hk]; exact neg_nonneg.mpr h
      exact ⟨⟨1,trivial,_,⟨a,h⟩,rfl⟩,⟨-1,trivial,_,⟨b,h'⟩,rfl⟩⟩
    · have h' : G (-((1:Circle),t)) ≤ 0 := by rw [hk]; exact neg_nonpos.mpr h
      exact ⟨⟨-1,trivial,_,⟨b,h'⟩,rfl⟩,⟨1,trivial,_,⟨a,h⟩,rfl⟩⟩
  obtain ⟨u,_,hu⟩ : (univ ∩ (L ∩ H)).Nonempty :=
    isPreconnected_closed_iff.mp isPreconnected_univ L H hl hh cover hn.1 hn.2
  obtain ⟨⟨v,a⟩,⟨ha,hga⟩,eq⟩ := hu.1
  obtain ⟨⟨w,b⟩,⟨hb,hgb⟩,eq'⟩ := hu.2
  change v = u at eq
  change w = u at eq'
  subst v w
  exact ⟨u,a,b,ha.2,hb.2,hga,hgb⟩

theorem theorem_2_36 {A B : Set ℂ} (ha : IsBounded A) (hb : IsBounded B) :
    ∃ p : CutLine, bisects A p ∧ bisects B p := by
  obtain ⟨R,hR,hsub⟩ := ha.subset_ball_lt 0 0
  have odd (C : Set ℂ) (p : CutLine) := (p041_l09 C p).2.2.2.2
  have root (u : Circle) : ∃ t ∈ Icc (-R) R, excess A (u,t) = 0 := by
    obtain ⟨t,ht,e⟩ := p041_l02 hR hsub u
    exact ⟨t,ht,sub_eq_zero.mpr e⟩
  obtain ⟨u,a,b,ea,eb,ga,gb⟩ := overlap (p040_l13 ha).2 (p040_l13 hb).2 (odd A) (odd B) root
  have gc : Continuous fun t => excess B (u,t) :=
    (p040_l13 hb).2.comp (continuous_const.prodMk continuous_id)
  have hm := increasingExcess ha u
  rcases le_total a b with h | h
  · obtain ⟨t,ht,e⟩ := intermediate_value_Icc h gc.continuousOn ⟨ga,gb⟩
    have k : excess A (u,t) = 0 :=
      le_antisymm ((hm ht.2).trans eb.le) (ea.ge.trans (hm ht.1))
    exact ⟨(u,t),sub_eq_zero.mp k,sub_eq_zero.mp e⟩
  · obtain ⟨t,ht,e⟩ := intermediate_value_Icc' h gc.continuousOn ⟨ga,gb⟩
    have k : excess A (u,t) = 0 :=
      le_antisymm ((hm ht.2).trans ea.le) (eb.ge.trans (hm ht.1))
    exact ⟨(u,t),sub_eq_zero.mp k,sub_eq_zero.mp e⟩
abbrev SimultaneousAreaBisection := @theorem_2_36

end
end Kinsey.TopologyOfSurfaces.Chapter02
