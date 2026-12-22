import Laures.ABasicCourseInTopology.Chapter05.Grassmann

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology Module Submodule MulAction
open scoped InnerProductSpace

variable {n : ℕ}

abbrev FullFlag (n : ℕ) :=
  {F : ∀ i : Fin (n+1), Planes ℂ n i.val // Monotone (fun i => (F i).val)}

scoped instance flagAction : MulAction (Rigid ℂ n) (FullFlag n) where
  smul g F := ⟨fun i => movePlane g (F.val i), fun _ _ h => map_mono (F.property h)⟩
  one_smul F := Subtype.ext (funext fun i => one_smul (Rigid ℂ n) (F.val i))
  mul_smul g h F := Subtype.ext (funext fun i => mul_smul g h (F.val i))

theorem exercise_5_2_92_action : ContinuousSMul (Rigid ℂ n) (FullFlag n) := by
  have ht : T2Space (Rigid ℂ n) := by
    have hi : Function.Injective (fun g : Rigid ℂ n => fun i => g (axes ℂ n i)) :=
      fun _ _ h => (axes ℂ n).toBasis.ext_linearIsometryEquiv (congrFun h)
    exact hi.isEmbedding_induced.t2Space
  haveI := compactRigid (K := ℂ) (n := n)
  constructor
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  haveI := compactFrames (K := ℂ) (k := i.val) (n := n)
  haveI := exercise_5_2_91_grassmann (K := ℂ) (k := i.val) (n := n)
  have hp := p101_l04 (K := ℂ) (k := i.val) (n := n)
  have hc : Continuous (fun p : Rigid ℂ n × Planes ℂ n i.val => movePlane p.1 p.2) := by
    have hd := (continuous_id (X := Rigid ℂ n)).prodMap hp.continuous
    apply (hd.isClosedMap.isQuotientMap hd (Function.surjective_id.prodMap hp.surjective)).continuous_iff.mpr
    change Continuous (fun pair : Rigid ℂ n × Frame ℂ n i.val =>
      movePlane pair.1 (frameSpan pair.2))
    simp_rw [move_span]
    have joint : Continuous (fun pair : Rigid ℂ n × Frame ℂ n i.val => pair.1 • pair.2) :=
      continuous_smul
    exact hp.continuous.comp joint
  have coordinate : Continuous (fun F : FullFlag n => F.val i) :=
    (continuous_apply (A := fun j : Fin (n+1) => Planes ℂ n j.val) i).comp continuous_subtype_val
  exact hc.comp (continuous_fst.prodMk (coordinate.comp continuous_snd))
abbrev UnitaryFlagAction := @exercise_5_2_92_action

def layer (F : FullFlag n) (i : Fin n) :=
  (F.val i.castSucc).valᗮ ⊓ (F.val i.succ).val

private theorem layerRank (F : FullFlag n) (i : Fin n) : finrank ℂ (layer F i) = 1 :=
  finrank_add_inf_finrank_orthogonal' (F.property i.castSucc_le_succ)
    (by rw [(F.val i.castSucc).property,(F.val i.succ).property] <;> rfl)

private def vec (F : FullFlag n) (i : Fin n) : layer F i :=
  stdOrthonormalBasis ℂ (layer F i) ⟨0,by rw [layerRank]; decide⟩

private theorem orthVec (F : FullFlag n) :
    Orthonormal ℂ (fun i => (vec F i : Coord ℂ n)) := by
  have aux (i j : Fin n) (h : i < j) :
      ⟪(vec F i : Coord ℂ n),(vec F j : Coord ℂ n)⟫_ℂ = 0 :=
    inner_right_of_mem_orthogonal
      (F.property (show i.succ ≤ j.castSucc from h) (vec F i).property.2)
      (vec F j).property.1
  refine ⟨fun i => (stdOrthonormalBasis ℂ (layer F i)).orthonormal.1 _,fun i j h => ?_⟩
  rcases h.lt_or_gt with h|h
  · exact aux i j h
  · exact inner_eq_zero_symm.mp (aux j i h)

def adapted (F : FullFlag n) := asBasis (K := ℂ) (n := n) ⟨_,orthVec F⟩

private theorem adapted_step (F : FullFlag n) (i : Fin n) :
    adapted F i ∈ layer F i := by
  simp only [adapted,asBasis_apply]
  exact (vec F i).property

private theorem adaptedPrefixSpan (F : FullFlag n) (j : Fin (n+1)) :
    (F.val j).val = span ℂ (range (adapted F ∘ Fin.castLE (Nat.le_of_lt_succ j.isLt))) := by
  let a := Fin.castLE (Nat.le_of_lt_succ j.isLt)
  have ha : Function.Injective a := Fin.castLE_injective (Nat.le_of_lt_succ j.isLt)
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact F.property (show (a i).succ ≤ j from i.isLt) (adapted_step F (a i)).2
  · rw [finrank_span_eq_card ((adapted F).orthonormal.comp a ha).linearIndependent,
      Fintype.card_fin,(F.val j).property]

private theorem flagMap (F E : FullFlag n) (g : Rigid ℂ n)
    (h : ∀ i, ∃ c : ℂ, g (adapted F i) = c • adapted E i) : g • F = E := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq _ (((g • F).val j).property.trans (E.val j).property.symm)
  change (F.val j).val.map g.toLinearEquiv.toLinearMap ≤ (E.val j).val
  rw [adaptedPrefixSpan F j,map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  let a := Fin.castLE (Nat.le_of_lt_succ j.isLt) i
  obtain ⟨c,hc⟩ := h a
  change g (adapted F a) ∈ (E.val j).val
  rw [hc]
  exact Submodule.smul_mem _ c (E.property (show a.succ ≤ j from i.isLt)
    (adapted_step E a).2)

theorem exercise_5_2_92_transitive : IsPretransitive (Rigid ℂ n) (FullFlag n) := by
  constructor
  intro F E
  refine ⟨(adapted F).equiv (adapted E) (Equiv.refl _),flagMap _ _ _ fun i => ⟨1,?_⟩⟩
  rw [OrthonormalBasis.equiv_apply_basis,Equiv.refl_apply,one_smul]
abbrev FlagTransitivity := @exercise_5_2_92_transitive

theorem exercise_5_2_92_stabilizer (F : FullFlag n) (g : Rigid ℂ n) :
    g ∈ stabilizer (Rigid ℂ n) F ↔
      ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ g (adapted F i) = c • adapted F i := by
  constructor
  · intro hg i
    have hm (j : Fin (n+1)) : (F.val j).val.map g.toLinearEquiv.toLinearMap = (F.val j).val := by
      have fixed : movePlane g (F.val j) = F.val j :=
        congrArg (fun E : FullFlag n => E.val j) (show g • F = F from hg)
      exact congrArg Subtype.val fixed
    have hp : g (adapted F i) ∈ layer F i := by
      obtain ⟨ho,hs⟩ := adapted_step F i
      constructor
      · rw [← hm i.castSucc,← map_orthogonal_equiv]
        exact ⟨_,ho,rfl⟩
      · rw [← hm i.succ]
        exact ⟨_,hs,rfl⟩
    have hline : ℂ ∙ adapted F i = layer F i :=
      Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr (adapted_step F i))
        (by rw [layerRank,finrank_span_singleton ((adapted F).orthonormal.ne_zero i)])
    rw [← hline,mem_span_singleton] at hp
    obtain ⟨c,hc⟩ := hp
    refine ⟨c,?_,hc.symm⟩
    simpa [norm_smul,(adapted F).orthonormal.1] using congrArg norm hc
  · intro h
    exact flagMap F F g fun i => by obtain ⟨c,_,hc⟩ := h i; exact ⟨c,hc⟩
abbrev FlagDiagonalStabilizer := @exercise_5_2_92_stabilizer

end Laures.ABasicCourseInTopology.Chapter05
