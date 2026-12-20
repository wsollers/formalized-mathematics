import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Ideals
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalZeros
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Directions
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Set Polynomial
open scoped Topology

variable {n k : ℕ}
abbrev BaseRing (n : ℕ) := O (0 : Space n)
abbrev CylinderRing (n : ℕ) := O (0 : Space n × ℂ)

def vertical (n : ℕ) : CylinderRing n :=
  germ 0 Prod.snd (Eventually.of_forall fun _ => differentiableAt_snd)

def evaluate (n : ℕ) : Polynomial (BaseRing n) →+* CylinderRing n :=
  eval₂RingHom (pull Prod.fst continuous_fst.continuousAt
    (Eventually.of_forall fun _ => differentiableAt_fst)) (vertical n)

def lowPoly (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) :
    Polynomial (BaseRing n) :=
  ∑ i : Fin k, monomial i.val (germ 0 (fun x => c x i)
    (d.mono fun _ h => differentiableAt_pi.mp h i))

lemma evaluate_low (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) :
    (evaluate n (lowPoly c d)).val =
      p167_l09 (0 : Space n × ℂ) (fun y => (low (c y.1)).eval y.2) := by
  have e : (fun y : Space n × ℂ => (low (c y.1)).eval y.2) =
      ∑ i : Fin k, fun y => c y.1 i * y.2 ^ i.val := by
    funext y
    simp [low,eval_finsetSum,Finset.sum_apply]
  change (definition_6_1_2 _).subtype (evaluate n (lowPoly c d)) = _
  rw [e,lowPoly,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evaluate,coe_eval₂RingHom,eval₂_monomial,map_mul,map_pow]
  rw [show (fun y : Space n × ℂ => c y.1 i * y.2 ^ i.val) =
    (fun y => c y.1 i) * (@Prod.snd (Space n) ℂ) ^ i.val from rfl,map_mul,map_pow]
  rfl

lemma evaluate_monic (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) :
    (evaluate n (X^k + lowPoly c d)).val =
      p167_l09 (0 : Space n × ℂ) (fun y => (universal (c y.1)).eval y.2) := by
  have e : (fun y : Space n × ℂ => (universal (c y.1)).eval y.2) =
      (@Prod.snd (Space n) ℂ)^k + fun y => (low (c y.1)).eval y.2 := by
    funext y; simp [universal]
  rw [e,map_add,map_add]
  change (evaluate n (X^k)).val + (evaluate n (lowPoly c d)).val = _
  rw [evaluate_low,map_pow]
  congr 1
  change (definition_6_1_2 _).subtype (evaluate n X ^ k) = _
  rw [map_pow,map_pow,evaluate,coe_eval₂RingHom,eval₂_X]
  rfl

def tiltedPull (a : Space n) : CylinderRing n ≃+* CylinderRing n :=
  exercise_6_4_3 (tilt a) (tilt a).symm
    (by simpa using (tilt a).continuous.tendsto 0)
    (by simpa using (tilt a).symm.continuous.tendsto 0)
    (Eventually.of_forall (tilt a).differentiable)
    (Eventually.of_forall (tilt a).symm.differentiable)
    (Eventually.of_forall (tilt a).apply_symm_apply)
    (Eventually.of_forall (tilt a).symm_apply_apply)

def restriction (n : ℕ) : CylinderRing n →+* O (0 : ℂ) :=
  pull (fun w => (0,w)) (tendsto_const_nhds.prodMk_nhds tendsto_id)
    (Eventually.of_forall fun _ => by fun_prop)

lemma good_tilt (I : Ideal (CylinderRing n)) (h : I ≠ ⊥) (t : I ≠ ⊤) :
    ∃ a : Space n, ∃ g ∈ I.comap (tiltedPull a).symm.toRingHom, restriction n g ≠ 0 := by
  obtain ⟨x,m,b⟩ := I.ne_bot_iff.mp h
  obtain ⟨f,d,rfl⟩ := represent x
  have z : f 0 = 0 := by
    by_contra e
    exact t (I.eq_top_of_isUnit_mem m ((exercise_6_1_4 _).mpr e))
  obtain ⟨a,_,_,k,_,order⟩ := exercise_6_2_5 d z
    (fun e => b (Subtype.ext e.germ_eq)) one_pos
  refine ⟨a,tiltedPull a (germ 0 f d),?_,?_⟩
  · exact Ideal.mem_comap.mpr (by simpa using m)
  · intro e
    have q : (fun w => f (tilt a (0,w))) =ᶠ[𝓝 (0:ℂ)] 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val e)
    have j := analyticOrderAt_eq_top.mpr q
    rw [order] at j
    simp at j

lemma prepare_element (g : CylinderRing n) (t : restriction n g ≠ 0) :
    ∃ (k : ℕ) (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x),
      c 0 = 0 ∧ Ideal.span {g} = Ideal.span {evaluate n (X^k + lowPoly c d)} := by
  obtain ⟨f,h,rfl⟩ := represent g
  have m : Tendsto (fun w : ℂ => ((0:Space n),w)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have b : AnalyticAt ℂ (fun w => f (0,w)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((m.eventually h).mono fun _ u => u.comp _ (by fun_prop))
  have l : ¬ (fun w => f (0,w)) =ᶠ[𝓝 (0:ℂ)] 0 := fun e => t (Subtype.ext e.germ_eq)
  obtain ⟨k,v,r,s,a⟩ := b.exists_eventuallyEq_pow_smul_nonzero_iff.mpr l
  obtain ⟨c,u,⟨z,d,e⟩,_⟩ := exercise_6_2_9 h (b.analyticOrderAt_eq_natCast.mpr ⟨v,r,s,a⟩)
  let q := germ 0 u (e.mono fun _ i => i.1)
  have unit : IsUnit q := (exercise_6_1_4 q).mpr e.self_of_nhds.2.1
  have prod : germ 0 f h = q * evaluate n (X^k + lowPoly c d) := by
    apply Subtype.ext
    change _ = q.val * (evaluate n _).val
    rw [evaluate_monic]
    exact (show f =ᶠ[𝓝 0] fun y => u y * (universal (c y.1)).eval y.2 from
      e.mono fun _ i => i.2.2).germ_eq
  exact ⟨k,c,d,z,by rw [prod,Ideal.span_singleton_mul_left_unit unit]⟩

lemma polynomial_reduction (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x)
    (z : c 0 = 0) (g : CylinderRing n) :
    ∃ q : CylinderRing n, ∃ r : Polynomial (BaseRing n),
      g = q * evaluate n (X^k + lowPoly c d) + evaluate n r := by
  obtain ⟨f,h,rfl⟩ := represent g
  obtain ⟨q,b,⟨db,e⟩,_⟩ := exercise_6_2_11 h z d
  refine ⟨germ 0 q (e.mono fun _ m => m.1),lowPoly b db,Subtype.ext ?_⟩
  change _ = (q : Germ (𝓝 (0 : Space n × ℂ)) ℂ) * (evaluate n _).val +
    (evaluate n _).val
  rw [evaluate_monic,evaluate_low]
  exact (show f =ᶠ[𝓝 0] fun y => q y * (universal (c y.1)).eval y.2 + (low (b y.1)).eval y.2
    from e.mono fun _ m => m.2).germ_eq

lemma cylinder_noetherian [IsNoetherianRing (BaseRing n)] :
    IsNoetherianRing (CylinderRing n) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  by_cases h : I = ⊥
  · rw [h]; exact Submodule.fg_bot
  by_cases t : I = ⊤
  · rw [t,← Ideal.span_singleton_one]; exact Submodule.fg_span_singleton _
  obtain ⟨a,g,m,r⟩ := good_tilt I h t
  let L := (tiltedPull a).symm
  let J := I.comap L.toRingHom
  obtain ⟨k,c,d,z,e⟩ := prepare_element g r
  have l : Ideal.span {g} ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr m
  rw [e] at l
  have v := p181_l26 (evaluate n) J _ ((Ideal.span_singleton_le_iff_mem J).mp l)
    (fun f _ => polynomial_reduction c d z f)
  rw [← Ideal.map_comap_of_surjective L.toRingHom L.surjective I]
  exact Ideal.FG.map v L.toRingHom

lemma zero_noetherian (n : ℕ) : IsNoetherianRing (BaseRing n) := by
  induction n with
  | zero =>
    let C : ℂ →+* BaseRing 0 :=
      { toFun := fun a => germ 0 (fun _ => a) (Eventually.of_forall fun _ => differentiableAt_const _)
        map_zero' := Subtype.ext rfl
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    apply isNoetherianRing_of_surjective ℂ _ C
    intro a
    obtain ⟨f,d,rfl⟩ := represent a
    exact ⟨f 0,Subtype.ext (show (fun _ => f 0) =ᶠ[𝓝 (0 : Space 0)] f from
      Eventually.of_forall fun x => congrArg f (Subsingleton.elim 0 x)).germ_eq⟩
  | succ n ih =>
    letI := ih
    letI := cylinder_noetherian (n := n)
    let L : (Space n × ℂ) ≃L[ℂ] Space (n+1) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Space,Module.finrank_prod])).toContinuousLinearEquiv
    exact isNoetherianRing_of_ringEquiv (CylinderRing n)
      (exercise_6_4_3 L.symm L (by simpa using L.symm.continuous.tendsto 0)
        (by simpa using L.continuous.tendsto 0)
        (Eventually.of_forall L.symm.differentiable) (Eventually.of_forall L.differentiable)
        (Eventually.of_forall L.symm_apply_apply) (Eventually.of_forall L.apply_symm_apply))

theorem theorem_6_4_1 (p : Space n) : IsNoetherianRing (O p) := by
  letI := zero_noetherian n
  apply isNoetherianRing_of_ringEquiv (BaseRing n)
  exact exercise_6_4_3 (fun x => x-p) (fun x => x+p)
    (by simpa using (show Continuous (fun x : Space n => x-p) by fun_prop).tendsto p)
    (by simpa using (show Continuous (fun x : Space n => x+p) by fun_prop).tendsto 0)
    (Eventually.of_forall fun _ => by fun_prop) (Eventually.of_forall fun _ => by fun_prop)
    (Eventually.of_forall fun _ => add_sub_cancel_right _ _)
    (Eventually.of_forall fun _ => sub_add_cancel _ _)
abbrev HolomorphicLocalRingNoetherian := @theorem_6_4_1

-- One good element suffices. Adding it to a generator with identically
-- vanishing vertical restriction makes the latter preparable as well.
theorem exercise_6_4_4 (I : Ideal (CylinderRing n)) (h : I ≠ ⊥) (t : I ≠ ⊤) :
    ∃ (a : Space n) (S : Finset (CylinderRing n)),
      I.comap (tiltedPull a).symm.toRingHom = Ideal.span (S : Set (CylinderRing n)) ∧
      ∀ g ∈ S, ∃ (k : ℕ) (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x),
        c 0 = 0 ∧ g = evaluate n (X^k + lowPoly c d) := by
  classical
  letI := zero_noetherian n
  letI := cylinder_noetherian (n := n)
  obtain ⟨a,g,m,r⟩ := good_tilt I h t
  let J := I.comap (tiltedPull a).symm.toRingHom
  let D := {v : CylinderRing n | v ∈ J ∧ ∃ (k : ℕ) (c : Space n → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x), c 0 = 0 ∧ v = evaluate n (X^k + lowPoly c d)}
  have good (v) (l : v ∈ J) (b : restriction n v ≠ 0) : v ∈ Ideal.span D := by
    obtain ⟨k,c,d,z,e⟩ := prepare_element v b
    have f := (Ideal.span_singleton_le_iff_mem J).mpr l
    rw [e] at f
    rw [← Ideal.span_singleton_le_iff_mem (Ideal.span D),e,Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨(Ideal.span_singleton_le_iff_mem J).mp f,k,c,d,z,rfl⟩
  have e : J = Ideal.span D := by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ l => l.1)
    intro v l
    by_cases z : restriction n v = 0
    · have u := good (v+g) (J.add_mem l m) (by rw [map_add,z,zero_add]; exact r)
      simpa using (Ideal.span D).sub_mem u (good g m r)
    exact good v l z
  obtain ⟨S,s,j⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := CylinderRing n) D).mp
    (IsNoetherian.noetherian _)
  exact ⟨a,S,e.trans j,fun _ l => (s l).2⟩
abbrev DistinguishedIdealGenerators := @exercise_6_4_4

theorem exercise_6_4_4_unit (n : ℕ) :
    definition_6_2_2_germ (n := n) 0 1 ∧ Ideal.span {evaluate n 1} = ⊤ := by
  exact ⟨⟨monic_one,natDegree_one,by simp⟩,by rw [map_one,Ideal.span_singleton_one]⟩
abbrev ConstantDistinguishedGenerator := exercise_6_4_4_unit

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
