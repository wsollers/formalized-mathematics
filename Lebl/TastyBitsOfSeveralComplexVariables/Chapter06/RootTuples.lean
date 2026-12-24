import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalElimination

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Metric SheetSelection FiniteProjection
open scoped Topology

namespace RootTuples
variable {n m : ℕ} {S : Set (Space n × Space m)}

section Pullback
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma pre {Y : Set H} (a : EquationsAt 0 Y) {f : E → H}
    (d : Differentiable ℂ f) (z : f 0 = 0) : EquationsAt 0 (f ⁻¹' Y) := by
  obtain ⟨V,F,o,i,D,e⟩ := a
  refine ⟨_,(fun g => g ∘ f) '' F,o.preimage d.continuous,show f 0 ∈ V by rwa [z],?_,?_⟩
  · rintro _ ⟨g,t,rfl⟩
    exact (D g t).comp d.differentiableOn (fun _ k => k)
  · intro x j
    simpa only [mem_preimage,forall_mem_image,Function.comp_apply] using e (f x) j

lemma congruent {Y Z : Set E} (a : EquationsAt 0 Y)
    (eq : ∀ᶠ z in 𝓝 0, z ∈ Y ↔ z ∈ Z) : EquationsAt 0 Z := by
  obtain ⟨V,F,o,i,d,b⟩ := a
  obtain ⟨W,s,w,t⟩ := _root_.mem_nhds_iff.mp eq
  exact ⟨V ∩ W,F,o.inter w,⟨i,t⟩,fun f g => (d f g).mono inter_subset_left,
    fun z hz => (s hz.2).symm.trans (b z hz.1)⟩
end Pullback

def contract (S : Set (Space n × Space m)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (0:Space n), ∀ y, (x,y) ∈ S → ∀ i, ‖y i‖ < ε

def forget (S : Set (Space n × Space (m+1))) :=
  {z : Space n × Space m | ∃ t, (z.1,join (z.2,t)) ∈ S}

lemma step {S : Set (Space n × Space (m+1))}
    (a : EquationsAt 0 S) (z : 0 ∈ S) (small : contract S) :
    EquationsAt 0 (forget S) := by
  let L : Space (n+m) ≃L[ℂ] (Space n × Space m) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv
  let f (w : Space (n+m+1)) := ((L (base w)).1,join ((L (base w)).2,w 0))
  have d : Differentiable ℂ f :=
    (L.differentiable.comp base.differentiable).fst.prodMk
      (join_diff.comp ((L.differentiable.comp base.differentiable).snd.prodMk (differentiable_apply 0)))
  have zero : f 0 = 0 := by simp [f]
  have mem : 0 ∈ f ⁻¹' S := show f 0 ∈ S by rwa [zero]
  have iso : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space (n+m)),t) ∈ f ⁻¹' S → t = 0 := by
    refine .of_forall fun t h => ?_
    by_contra ne
    have b : ((0:Space n),join ((0:Space m),t)) ∈ S := by simpa [f] using h
    exact lt_irrefl ‖t‖ ((small _ (norm_pos_iff.mpr ne)).self_of_nhds _ b 0)
  obtain ⟨C⟩ := prepare mem (pre a d zero) iso
  have l : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
  refine congruent (pre C.baseAnalytic L.symm.differentiable (map_zero _)) ?_
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp (join_lim.eventually C.projectNear)
  filter_upwards [l.eventually (C.liftNear (Eventually.of_forall fun _ => True.intro)),
    l.eventually (isOpen_ball.eventually_mem (mem_ball_self rp)),
    continuous_fst.continuousAt.eventually (small r rp)] with w g v k
  constructor
  · intro h
    obtain ⟨t,y,_⟩ := g h
    exact ⟨t,by simpa [f] using y⟩
  rintro ⟨t,h⟩
  have i : (L.symm w,t) ∈ ball 0 r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt v (by rw [Prod.snd_zero,dist_zero_right]; exact k _ h 0)
  have e : join (L.symm w,t) ∈ f ⁻¹' S := by simpa [f] using h
  simpa [Cylinder.lower] using b i e

lemma eliminate (a : EquationsAt 0 S) (z : 0 ∈ S) (small : contract S) :
    EquationsAt 0 {x : Space n | ∃ y, (x,y) ∈ S} := by
  induction m with
  | zero =>
    refine congruent (pre a (f := fun x : Space n => (x,0)) (by fun_prop) rfl) ?_
    exact .of_forall fun _ => ⟨fun h => ⟨_,h⟩,fun ⟨y,h⟩ => by
      rwa [Subsingleton.elim y 0] at h⟩
  | succ m ih =>
    have mem : 0 ∈ forget S := ⟨0,by change ((0:Space n),join ((0:Space m),0)) ∈ S; rw [join_zero]; exact z⟩
    have s : contract (forget S) := by
      intro r pos
      filter_upwards [small r pos] with x h
      rintro y ⟨t,e⟩ i
      exact h _ e i.succ
    refine congruent (ih (step a z small) mem s) ?_
    refine .of_forall fun x => ?_
    constructor
    · rintro ⟨y,t,h⟩; exact ⟨_,h⟩
    rintro ⟨y,h⟩
    exact ⟨base y,y 0,by simpa⟩


open Polynomial

def labels (P : Space n → ℂ[X]) (x : Space n) (y : Space m) :=
  ∀ t, (P x).eval t = ∏ i, (t - y i)

lemma root {P : Space n → ℂ[X]} {x : Space n} {y : Space m}
    (h : labels P x y) (t : ℂ) : (P x).eval t = 0 ↔ ∃ i, t = y i := by
  rw [h t]
  simp [Finset.prod_eq_zero_iff,sub_eq_zero]

lemma enumerate (p : ℂ[X]) (mon : p.Monic) (deg : p.natDegree = m) :
    ∃ y : Space m, ∀ t, p.eval t = ∏ i, (t - y i) := by
  have h : p.roots.toList.length = m := by
    rw [Multiset.length_toList,← (IsAlgClosed.splits p).natDegree_eq_card_roots,deg]
  rw [← h]
  let y := p.roots.toList.get
  have e : Finset.univ.val.map y = p.roots := by
    rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  refine ⟨y,fun t => ?_⟩
  have prod : p = ∏ i, (X - C (y i)) := by
    have a := (IsAlgClosed.splits p).eq_prod_roots_of_monic mon
    rw [← e,Multiset.map_map] at a
    exact a
  conv_lhs => rw [prod]
  simp [eval_prod]

variable {Y : Set (Space (n+1))}

/-- Mark the positions of a list of roots, including repetitions,
at which all the additional equations vanish. -/
def marked (P : Space n → ℂ[X]) (Y : Set (Space (n+1))) (I : Finset (Fin m)) :=
  {u : Space n × Space m | labels P u.1 u.2 ∧ ∀ i ∈ I, join (u.1,u.2 i) ∈ Y}

lemma markEquations (A : Cylinder Y) (a : EquationsAt 0 Y) (I : Finset (Fin A.degree)) :
    EquationsAt 0 (marked A.poly Y I) := by
  let U := A.domain ×ˢ (univ : Set (Space A.degree))
  let F (t : ℂ) (z : Space n × Space A.degree) := (A.poly z.1).eval t - ∏ i, (t - z.2 i)
  have o : IsOpen U := A.distinguished.1.prod isOpen_univ
  have eq : EquationsAt 0 {z : Space n × Space A.degree | labels A.poly z.1 z.2} := by
    refine ⟨U,range F,o,⟨A.distinguished.2.1,trivial⟩,?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      have d : DifferentiableOn ℂ (fun z : Space n × Space A.degree => (A.poly z.1).eval t) U :=
        (weier_diff A.distinguished univ).comp
          (differentiableOn_fst.prodMk (differentiableOn_const _)) (fun _ j => ⟨j.1,trivial⟩)
      have products (s : Finset (Fin A.degree)) :
          DifferentiableOn ℂ (fun z : Space n × Space A.degree => ∏ i ∈ s, (t - z.2 i)) U := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s h ih =>
          simp only [Finset.prod_insert h]
          exact DifferentiableOn.mul (by fun_prop) ih
      exact d.sub (products Finset.univ)
    intro z _
    simp [F,labels,sub_eq_zero]
  induction I using Finset.induction_on with
  | empty => simpa [marked] using eq
  | @insert i I _ ih =>
    let g : Space n × Space A.degree → Space (n+1) := fun z => join (z.1,z.2 i)
    have d : Differentiable ℂ g := join_diff.comp (f := fun z : Space n × Space A.degree => (z.1,z.2 i)) (by fun_prop)
    refine congruent (meet_equations ih (pre a d join_zero)) ?_
    exact .of_forall fun z => by simp [marked,g,and_left_comm,and_comm]

lemma markProjection (A : Cylinder Y) (a : EquationsAt 0 Y) (mbr : 0 ∈ Y)
    (I : Finset (Fin A.degree)) :
    EquationsAt 0 {x | ∃ y, (x,y) ∈ marked A.poly Y I} := by
  have origin : 0 ∈ marked A.poly Y I := by
    refine ⟨?_,fun _ _ => show join ((0:Space n),0) ∈ Y by simpa using mbr⟩
    intro t
    simp [A.distinguished.2.2.2.1]
  apply eliminate (markEquations A a I) origin
  intro ε pos
  have near : ∀ᶠ u in 𝓝 (0:Space n × ℂ), u.2 ∈ ball (0:ℂ) ε :=
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self pos))
  filter_upwards [A.small near] with x h
  intro y i j
  exact mem_ball_zero_iff.mp (h (y j) ((root i.1 _).mpr ⟨_,rfl⟩))


def level (A : Cylinder Y) (j : ℕ) :=
  {x | ∃ I : Finset (Fin A.degree), j ≤ I.card ∧ ∃ y, (x,y) ∈ marked A.poly Y I}

lemma analytic (A : Cylinder Y) (a : EquationsAt 0 Y) (mbr : 0 ∈ Y) (j : ℕ) :
    EquationsAt 0 (level A j) := by
  classical
  let S := Finset.univ.filter (fun I : Finset (Fin A.degree) => j ≤ I.card)
  have h (s : Finset (Finset (Fin A.degree))) :
      EquationsAt 0 {x | ∃ I ∈ s, ∃ y, (x,y) ∈ marked A.poly Y I} := by
    induction s using Finset.induction_on with
    | empty => simpa using (LocalElimination.empty (x := (0:Space n)))
    | @insert I s _ ih =>
      exact congruent (LocalElimination.union (markProjection A a mbr I) ih)
        (.of_forall fun z => by simp)
  simpa [S,level] using h S

lemma origin (A : Cylinder Y) (mbr : 0 ∈ Y) {j : ℕ} (h : j ≤ A.degree) :
    0 ∈ level A j := by
  refine ⟨Finset.univ,by simpa using h,0,?_,fun _ _ => ?_⟩
  · intro t
    simp [A.distinguished.2.2.2.1]
  · simpa using mbr

end RootTuples


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
