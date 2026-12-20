import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Surrounding

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set OnePoint Chapter01 Chapter03 Chapter04 Chapter05
variable {U : Set ℂ}

theorem p163_l56 (o : IsOpen U) (n : ¬ IsConnected (finPt '' U)ᶜ) :
    ∃ K : Set ℂ, K.Nonempty ∧ IsCompact K ∧ Disjoint K U ∧ IsOpen (U ∪ K) := by
  let S := (finPt '' U)ᶜ
  have w : ∞ ∈ S := OnePoint.infty_notMem_image_coe
  have c : IsClosed S := (OnePoint.isOpen_image_coe.mpr o).isClosed_compl
  have h : ¬ IsPreconnected S := fun e => n ⟨⟨_,w⟩,e⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed c] at h
  push Not at h
  obtain ⟨A,B,a,b,m,d,x,y⟩ := h
  suffices k : ∃ T, IsClosed T ∧ T ⊆ S ∧ T.Nonempty ∧ ∞ ∉ T ∧ IsClosed (S \ T) by
    obtain ⟨T,t,s,e,r,q⟩ := k
    have l := planeLift r
    refine ⟨planePart T,image_nonempty.mp (l.symm ▸ e),planeCompact t.isCompact r,
      Set.disjoint_left.mpr (fun _ hz j => s hz (mem_image_of_mem _ j)),?_⟩
    apply OnePoint.isOpen_image_coe.mp
    rw [image_union,l]
    have j : (finPt '' U ∪ T)ᶜ = S \ T := by ext; simp [S]
    exact isClosed_compl_iff.mp (by rw [j]; exact q)
  have chooseSide (P Q : Set RiemannSphere) (p : IsClosed P) (q : IsClosed Q)
      (g : Disjoint P Q) (r : S ⊆ P ∪ Q) (t : ∞ ∈ P) (i : ¬ S ⊆ P) :
      ∃ T, IsClosed T ∧ T ⊆ S ∧ T.Nonempty ∧ ∞ ∉ T ∧ IsClosed (S \ T) := by
    obtain ⟨z,hz,v⟩ := not_subset.mp i
    refine ⟨S ∩ Q,c.inter q,inter_subset_left,⟨z,hz,(r hz).resolve_left v⟩,
      fun j => Set.disjoint_left.mp g t j.2,?_⟩
    have e : S \ (S ∩ Q) = S ∩ P := by
      ext x
      exact ⟨fun j => ⟨j.1,(r j.1).resolve_right (fun k => j.2 ⟨j.1,k⟩)⟩,
        fun j => ⟨j.1,fun l => Set.disjoint_left.mp g j.2 l.2⟩⟩
    rw [e]; exact c.inter p
  exact (m w).elim (fun t => chooseSide A B a b d m t x)
    (fun t => chooseSide B A b a d.symm (by rw [union_comm]; exact m) t y)
abbrev SplitOffFinitePlaneObstacle := @p163_l56

theorem p163_l59 (o : IsOpen U) (n : ¬ IsConnected (finPt '' U)ᶜ) :
    ∃ p ∉ U, ∃ A : Chain U, UnitCycle A ∧ Winding A p = 1 := by
  obtain ⟨K,⟨p,hp⟩,c,d,v⟩ := p163_l56 o n
  obtain ⟨A,j,_,_,k⟩ := lemma_6_3_7 v c subset_union_right
    (show (U ∪ K) \ K ⊆ U from fun _ h => h.1.resolve_right h.2)
  exact ⟨p,Set.disjoint_left.mp d hp,A,j,(k hp).2⟩
abbrev ObstacleHasUnitWinding := @p163_l59

/-- Converse announced on p. 102 and proved by the surrounding cycle in §6.3.3. -/
theorem p102_l66 (simplyConnected : Simply U) : IsConnected (finPt '' U)ᶜ := by
  by_contra complementDisconnected
  obtain ⟨point, pointOutside, surroundingCycle, isUnitCycle, windingOne⟩ :=
    p163_l59 simplyConnected.1.1 complementDisconnected
  have windingZero := simplyConnected.2 surroundingCycle isUnitCycle.1 point pointOutside
  exact zero_ne_one (windingZero.symm.trans windingOne)
abbrev SimplyImpliesConnectedComplement := @p102_l66

theorem theorem_6_3_8 (domain : PlaneDomain U) : IsConnected (finPt '' U)ᶜ ↔ Simply U :=
  ⟨proposition_4_3_7 domain, p102_l66⟩
abbrev SphereComplementCriterion := @theorem_6_3_8

theorem exercise_6_3_16_a (u : PlaneDomain U) (h : ¬ Simply U) :
    ∃ p ∉ U, ∃ A : Chain U, Cycle A ∧ Winding A p = 1 := by
  obtain ⟨p,n,A,j,k⟩ := p163_l59 u.1 (fun e => h ((theorem_6_3_8 u).mp e))
  exact ⟨p,n,A,j.1,k⟩
abbrev UnitTurnWitness := @exercise_6_3_16_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
