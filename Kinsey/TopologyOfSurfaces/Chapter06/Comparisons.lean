import Kinsey.TopologyOfSurfaces.Chapter06.Unions

namespace Kinsey.TopologyOfSurfaces.Chapter06

open Chapter05
noncomputable section

theorem p134_l14_counterexample :
    let u := [(false,true),(true,true),(false,false),(true,false)]
    let v := [(false,true),(false,false),(true,true),(true,false)]
    u ≠ v ∧ rim u = rim v := by
  dsimp only
  exact ⟨by decide,by simp [rim,signed] <;> abel⟩
abbrev IncidenceForgetsOrder := p134_l14_counterexample

theorem p134_l14 [DecidableEq E] (w : List (E × Bool)) (e : E) :
    rim w e = (w.count (e,true) : ℤ) - w.count (e,false) := by
  induction w with
  | nil => simp [rim]
  | cons p w ih =>
    obtain ⟨a,s⟩ := p
    rw [rim,Finsupp.add_apply,ih]
    by_cases h : a = e <;> cases s <;> simp [signed,atom,h] <;> ring
abbrev IncidenceCountsTraversals := @p134_l14

theorem p136_l08_counterexample :
    let L : Chapter05.Links Bool Bool := fun e _ => e
    IsCycle (incidence L) (atom false + atom true) ∧
      ¬ Chapter05.Reach L Finset.univ false true := by
  intro L
  refine ⟨by simp [IsCycle,definition_6_8,incidence,ends,L],?_⟩
  intro h
  exact Bool.false_ne_true (Chapter05.respects L h id (fun _ _ => rfl))
abbrev CycleOnDisconnectedLoops := p136_l08_counterexample

lemma rim_append (u w : List (E × Bool)) : rim (u ++ w) = rim u + rim w := by
  induction u with
  | nil => simp [rim]
  | cons p u ih => obtain ⟨e,s⟩ := p; simp [rim,ih,add_assoc]

lemma walk_append {L : Links V E} {u w : List (E × Bool)} {x y z : V}
    (hu : Walk L x u y) (hw : Walk L y w z) : Walk L x (u ++ w) z := by
  induction u generalizing x with
  | nil => change x = y at hu; exact hu ▸ hw
  | cons p u ih => obtain ⟨e,s⟩ := p; exact ⟨hu.1,ih hu.2⟩

def back (w : List (E × Bool)) := (w.map fun p => (p.1,!p.2)).reverse

lemma rim_back (w : List (E × Bool)) : rim (back w) = -rim w := by
  induction w with
  | nil => simp [back,rim]
  | cons p w ih =>
    obtain ⟨e,s⟩ := p
    rw [show back ((e,s) :: w) = back w ++ [(e,!s)] by simp [back],rim_append,ih]
    cases s <;> simp [rim,signed]

lemma walk_back {L : Links V E} {w : List (E × Bool)} {x y : V}
    (h : Walk L x w y) : Walk L y (back w) x := by
  induction w generalizing x with
  | nil => exact Eq.symm h
  | cons p w ih =>
    obtain ⟨e,s⟩ := p
    rw [show back ((e,s) :: w) = back w ++ [(e,!s)] by simp [back]]
    exact walk_append (ih h.2) ⟨by simp,h.1⟩

def joined (L : Links V E) : Setoid V where
  r x y := ∃ w, Walk L x w y
  iseqv := ⟨fun _ => ⟨[],rfl⟩,fun ⟨_,h⟩ => ⟨_,walk_back h⟩,
    fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,walk_append h k⟩⟩

-- A sum of loops, not one loop: added because of Errata Kinsey-035.
theorem p136_l08_corrected (L : Links V E) (z : Chain E) :
    IsCycle (incidence L) z ↔
      z ∈ Submodule.span ℤ {c | ∃ x w, Walk L x w x ∧ rim w = c} := by
  constructor
  · intro hz
    let s := joined L
    let r (v : V) : V := (Quotient.mk s v).out
    have hr (v : V) : ∃ w, Walk L (r v) w v := Quotient.mk_out (s := s) v
    choose p hp using hr
    let P : Chain V →ₗ[ℤ] Chain E := definition_6_7 fun v => rim (p v)
    let T : Chain E →ₗ[ℤ] Chain E := LinearMap.id - P.comp (incidence L)
    have hT : T z = z := by
      have h0 : incidence L z = 0 := hz
      simp [T,h0]
    have he (e : E) : T (atom e) ∈
        Submodule.span ℤ {c | ∃ x w, Walk L x w x ∧ rim w = c} := by
      apply Submodule.subset_span
      have hs : r (L e true) = r (L e false) :=
        congrArg Quotient.out (Quotient.sound (s := s)
          (⟨[(e,false)],by simp [Walk]⟩ : ∃ w, Walk L (L e true) w (L e false)))
      refine ⟨r (L e false),p (L e false) ++ ((e,true) :: back (p (L e true))),
        walk_append (hp _) ⟨by simp,?_⟩,?_⟩
      · rw [← hs]; exact walk_back (hp _)
      · rw [rim_append,rim,rim_back]
        simp [T,P,incidence,ends,signed]
        abel
    rw [← hT,show T = definition_6_7 (fun e => T (atom e)) from cells_ext (by simp)]
    rw [definition_6_7,Finsupp.lift_apply]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (he e)
  · intro h
    change z ∈ LinearMap.ker (incidence L)
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨x,w,hw,rfl⟩
    exact (telescope L w x x hw).trans (sub_self _)
abbrev CyclesAreSumsOfLoops := @p136_l08_corrected

theorem p142_l32_local :
    let z := rim [((0 : Fin 5),true),(1,true),(2,false)] -
      rim [(3,true),(4,false),(1,false)]
    z 1 = 2 ∧ z 0 = 1 ∧ z ≠ (2 : ℤ) • atom 1 ∧ z ≠ (-2 : ℤ) • atom 1 := by
  intro z
  have h : z 0 = 1 := by norm_num [z,rim,signed,atom,Finsupp.single_apply] <;> decide
  refine ⟨by norm_num [z,rim,signed,atom,Finsupp.single_apply] <;> decide,h,?_,?_⟩ <;>
    intro e <;> rw [e] at h <;> norm_num [atom,Finsupp.single_apply] at h
abbrev DoublingIsLocal := p142_l32_local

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
