import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts
import Kinsey.TopologyOfSurfaces.Chapter06.Unions

namespace Kinsey.TopologyOfSurfaces.Chapter06
open Chapter04 Set Module
noncomputable section

abbrev ProjectiveWedge (p : ProjectivePlane) :=
  {z : ProjectivePlane × Circle // z.1 = p ∨ z.2 = 1}

private lemma nearby {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [PreconnectedSpace X] [Nontrivial X] (f : X → Y)
    (hf : Continuous f) (hi : Function.Injective f) (a : X)
    {U : Set Y} (hu : IsOpen U) (ha : f a ∈ U) :
    ∃ b, f b ∈ U ∧ f b ≠ f a := by
  by_contra! h
  have eq : f ⁻¹' U = {a} := by
    ext b
    exact ⟨fun hb => hi (h b hb),fun hb => (Set.eq_of_mem_singleton hb).symm ▸ ha⟩
  have hc : IsClopen ({a} : Set X) := ⟨isClosed_singleton,eq ▸ hu.preimage hf⟩
  exact singleton_ne_univ _ (hc.eq_univ (singleton_nonempty _))

private lemma wedgeNotRound (p : ProjectivePlane) :
    ¬ RoundAt 2 (⟨(p,1),.inl rfl⟩ : ProjectiveWedge p) := by
  let o : ProjectiveWedge p := ⟨(p,1),.inl rfl⟩
  intro h
  obtain ⟨U,hu,ho,⟨e⟩⟩ := (p071_l04 o).mp h
  let v := e ⟨o,ho⟩
  have punctured : IsPreconnected (U \ {o}) := by
    have hc : IsPathConnected ({v}ᶜ : Set (Chapter02.Point 2)) :=
      isPathConnected_compl_singleton_of_one_lt_rank
        (one_lt_rank_of_one_lt_finrank (by simp [Chapter02.Point,Chapter02.p013_l25])) _
    have image : (fun t => (e.symm t).val) '' {v}ᶜ = U \ {o} := by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        refine ⟨(e.symm t).property,fun he => ht ?_⟩
        exact e.symm.injective (by unfold v; rw [e.symm_apply_apply]; exact Subtype.ext he)
      · rintro ⟨hz,hne⟩
        exact ⟨e ⟨z,hz⟩,fun he => hne (congrArg Subtype.val (e.injective he)),by simp⟩
    rw [← image]
    exact (hc.image (continuous_subtype_val.comp e.symm.continuous)).isConnected.isPreconnected
  let A := {z : ProjectiveWedge p | z.val.1 ≠ p}
  let B := {z : ProjectiveWedge p | z.val.2 ≠ 1}
  have ha : IsOpen A := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.fst
  have hb : IsOpen B := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.snd
  have dis : Disjoint A B := disjoint_left.mpr fun z hz hw => z.property.elim hz hw
  have cover : U \ {o} ⊆ A ∪ B := by
    intro z hz
    by_cases eq : z.val.1 = p
    · exact .inr (fun he => hz.2 (Subtype.ext (Prod.ext eq he)))
    exact .inl eq
  obtain ⟨V,_,hp,⟨chart⟩⟩ := (p071_l04 p).mp (p077_l04.2 p)
  let left (t : Chapter02.Point 2) : ProjectiveWedge p := ⟨((chart.symm t).val,1),.inr rfl⟩
  let right (z : Circle) : ProjectiveWedge p := ⟨(p,z),.inl rfl⟩
  have base : left (chart ⟨p,hp⟩) = o := by simp [left,o]
  obtain ⟨t,ht,hn⟩ := nearby left (by unfold left; fun_prop)
    (fun _ _ eq => chart.symm.injective (Subtype.ext
      (congrArg (fun z : ProjectiveWedge p => z.val.1) eq))) (chart ⟨p,hp⟩) hu (by rwa [base])
  rw [base] at hn
  letI : Nontrivial Circle := ⟨⟨-1,1,Circle.neg_ne_self 1⟩⟩
  obtain ⟨z,hz,hm⟩ := nearby right (by unfold right; fun_prop)
    (fun _ _ eq => congrArg (fun w : ProjectiveWedge p => w.val.2) eq) 1 hu ho
  have sub : U \ {o} ⊆ A := punctured.subset_left_of_subset_union ha hb dis cover
    ⟨left t,⟨ht,hn⟩,fun he => hn (Subtype.ext (Prod.ext he rfl))⟩
  exact sub (show right z ∈ U \ {o} from ⟨hz,hm⟩) rfl

theorem p146_l18 (p : ProjectivePlane) :
    Answer (0 : Pair →ₗ[ℤ] ℤ) (klein 0) Null (ℤ × ZMod 2) ℤ ∧
    Surface KleinBottle ∧ ¬ Surface (ProjectiveWedge p) :=
  ⟨p146_l16,p073_l16,fun h => wedgeNotRound p (h.2 _)⟩
abbrev SameHomologyOnlyOneSurface := p146_l18

end
end Kinsey.TopologyOfSurfaces.Chapter06
