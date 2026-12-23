import Kinsey.TopologyOfSurfaces.Chapter06.Unions

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

theorem p134_l14_counterexample :
    let u := [(false,true),(true,true),(false,false),(true,false)]
    let v := [(false,true),(false,false),(true,true),(true,false)]
    u ≠ v ∧ rim u = rim v := by
  dsimp only
  exact ⟨by decide,by simp [rim,signed] <;> abel⟩
abbrev IncidenceForgetsOrder := p134_l14_counterexample

theorem p136_l08_counterexample :
    let L : Chapter05.Links Bool Bool := fun e _ => e
    IsCycle (incidence L) (atom false + atom true) ∧
      ¬ Chapter05.Reach L Finset.univ false true := by
  intro L
  refine ⟨by simp [IsCycle,definition_6_8,incidence,ends,L],?_⟩
  intro h
  exact Bool.false_ne_true (Chapter05.respects L h id (fun _ _ => rfl))
abbrev CycleOnDisconnectedLoops := p136_l08_counterexample

theorem p142_l32_counterexample :
    let z := rim [((0 : Fin 5),true),(1,true),(2,false)] -
      rim [(3,true),(4,false),(1,false)]
    z 1 = 2 ∧ z 0 = 1 ∧ z ≠ (2 : ℤ) • atom 1 ∧ z ≠ (-2 : ℤ) • atom 1 := by
  intro z
  have h : z 0 = 1 := by norm_num [z,rim,signed,atom,Finsupp.single_apply] <;> decide
  refine ⟨by norm_num [z,rim,signed,atom,Finsupp.single_apply] <;> decide,h,?_,?_⟩ <;>
    intro e <;> rw [e] at h <;> norm_num [atom,Finsupp.single_apply] at h
abbrev DoublingIsLocal := p142_l32_counterexample

theorem table_6_1 :
    Answer segment (0 : ℤ →ₗ[ℤ] ℤ) ℤ Null ℤ ∧
    Answer (0 : Pair →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Pair) ℤ Pair ℤ ∧
    Answer (0 : Pair →ₗ[ℤ] ℤ) (klein 0) Null (ℤ × ZMod 2) ℤ ∧
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (winding 2) Null (ZMod 2) ℤ ∧
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ) Null ℤ ℤ ∧
    Answer cylinderEdge cylinderFace Null ℤ ℤ ∧
    Answer bandEdge bandFace Null ℤ ℤ ∧
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) Null Null ℤ :=
  ⟨example_6_16,exercise_6_10_2,example_6_19,exercise_6_10_1,
    exercise_6_10_6,exercise_6_10_4,exercise_6_10_5,exercise_6_10_3⟩
abbrev IntegralHomologyTable := table_6_1

theorem p146_l25_counterexample :
    let b := integral (fun x : Pair => 6*x.1+9*x.2) (by intros; simp <;> omega)
    Computes (0 : ℤ →ₗ[ℤ] ℤ) b (ZMod 3) ∧
      b (-1,1) = 3 ∧ b (1,0) ≠ 3 ∧ b (0,1) ≠ 3 := by
  intro b
  refine ⟨?_,by norm_num [b],by norm_num [b],by norm_num [b]⟩
  apply computation_6_15 _ _ (fun _ => rfl) (residue 3)
  · intro a
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective a
    exact ⟨z,rfl,hz⟩
  · intro z _
    change (z : ZMod 3) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨(-k,k),by norm_num [b] <;> ring⟩
    · rintro ⟨x,rfl⟩
      exact ⟨2*x.1+3*x.2,by norm_num [b] <;> ring⟩
abbrev RelationNeedNotBeASingleFace := p146_l25_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter06
