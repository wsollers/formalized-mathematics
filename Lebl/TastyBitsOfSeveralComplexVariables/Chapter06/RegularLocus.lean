import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Hypervarieties
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Series
import Mathlib.Topology.GDelta.Basic
import Mathlib.Order.SuccPred.Archimedean

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Function Chapter01
open scoped Topology
variable {n k l : ℕ} {U X : Set (Space n)} {p : Space n}

lemma interior_chart (h : X ∈ 𝓝 p) : GraphAt X p n :=
  ⟨mem_of_mem_nhds h,Embedding.refl _,id,
    (eventually_mem_set.mpr h).mono fun _ b => ⟨differentiableAt_id,b,rfl⟩,
    Eventually.of_forall fun _ _ => rfl⟩

theorem p185_l16 :
    ∃ X : Set (Space 2), Subvariety univ X ∧ GraphAt X 0 0 ∧ GraphAt X ![1,0] 1 := by
  let X := {z : Space 2 | z = 0 ∨ z 0 = 1}
  have m : (0 : Space 2) ∈ X := Or.inl rfl
  refine ⟨X,eqns isOpen_univ (subset_univ _) (fun i z => z i * (z 0 - 1))
    (fun _ => by fun_prop) ?_,p185_l20 m ?_,?_⟩
  · intro z _
    refine ⟨fun h i => ?_,fun h => ?_⟩
    · rcases h with h|h <;> simp [h]
    · by_cases e : z 0 = 1
      · exact Or.inr e
      exact Or.inl (funext fun i => (mul_eq_zero.mp (h i)).resolve_right (sub_ne_zero.mpr e))
  · filter_upwards [(continuous_apply 0).continuousAt.eventually_ne
      (show (0 : Space 2) 0 ≠ 1 from zero_ne_one)] with z h using fun i => i.resolve_right h
  · let g (t : Space 1) : Space 2 := ![1,t 0]
    have d : Differentiable ℂ g := differentiable_pi.mpr fun i => by
      fin_cases i <;> simp [g] <;> fun_prop
    refine ⟨Or.inr rfl,Fin.succEmb 1,g,Eventually.of_forall fun y =>
      ⟨d _,Or.inr rfl,by funext j; fin_cases j; rfl⟩,?_⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne
      (show (![1,0] : Space 2) 0 ≠ 0 from one_ne_zero)] with z h
    intro i
    have z0 : z 0 = 1 := i.resolve_left (fun u => h (by rw [u]; rfl))
    funext j; fin_cases j
    · exact z0.symm
    · rfl
abbrev MixedRegularDimensions := p185_l16

theorem p187_l08 {X : Set (Space 1)} {p : Space 1} (a : EquationsAt p X) (m : p ∈ X) :
    GraphAt X p 0 ∨ GraphAt X p 1 := by
  by_cases h : X ∈ 𝓝 p
  · exact Or.inr (interior_chart h)
  left
  apply p185_l20 m
  obtain ⟨V,F,o,b,d,e⟩ := a
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds b)
  obtain ⟨f,i,v⟩ : ∃ f ∈ F, ¬ EqOn f 0 (ball p r) := by
    by_contra! t
    apply h
    filter_upwards [ball_mem_nhds p rp] with q u using (e _ (s u)).mpr fun g j => t g j u
  let L (w : ℂ) : Space 1 := fun _ => w
  have l : Differentiable ℂ L := by unfold L; fun_prop
  have inv (z : Space 1) : L (z 0) = z := by funext j; fin_cases j; rfl
  have t : AnalyticAt ℂ (f ∘ L) (p 0) :=
    ((d f i).comp l.differentiableOn (mapsTo_preimage _ _)).analyticAt
      ((o.preimage l.continuous).mem_nhds (by rw [mem_preimage,inv]; exact b))
  have z := t.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro u
    apply v
    apply Chapter03.extend_germ ⟨isOpen_ball,isConnected_ball rp⟩ ((d f i).mono s)
      (differentiableOn_const 0) (mem_ball_self rp)
    filter_upwards [(continuous_apply 0).continuousAt.eventually u] with x hx
    simpa [inv] using hx)
  filter_upwards [o.mem_nhds b,
    (continuous_apply 0).continuousAt.eventually (eventually_nhdsWithin_iff.mp z)] with x hx u
  intro y
  by_contra ne
  have q : x 0 ≠ p 0 := fun c => ne ((inv x).symm.trans ((congrArg L c).trans (inv p)))
  exact u q (by simpa [inv] using (e x hx).mp y f i)
abbrev OneVariableRegular := @p187_l08

private lemma pull_equations {g : Space k → Space n} {x : Space k}
    (h : EquationsAt (g x) X) (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) :
    EquationsAt x (g ⁻¹' X) := by
  obtain ⟨V,F,o,t,a,e⟩ := h
  obtain ⟨W,s,b,m⟩ := mem_nhds_iff.mp (d.and (d.self_of_nhds.continuousAt.eventually
    (o.eventually_mem t)))
  refine ⟨W,(fun f => f ∘ g) '' F,b,m,?_,?_⟩
  · rintro _ ⟨f,i,rfl⟩
    exact (a _ i).comp (fun _ u => (s u).1.differentiableWithinAt) fun _ u => (s u).2
  · intro y u
    rw [mem_preimage,e _ (s u).2]
    simp

private lemma lift_chart {i : Fin k ↪ Fin n} {g : Space k → Space n} {x : Space k}
    (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y ∧ axes i (g y) = y)
    (e : ∀ᶠ z in 𝓝 (g x), z ∈ X → g (axes i z) = z)
    (h : GraphAt (g ⁻¹' X) x l) : GraphAt X (g x) l := by
  obtain ⟨m,j,f,a,b⟩ := h
  have c : Tendsto f (𝓝 (axes j x)) (𝓝 x) := by
    simpa only [b.self_of_nhds m] using a.self_of_nhds.1.continuousAt.tendsto
  refine ⟨m,j.trans i,g ∘ f,?_,?_⟩
  · change ∀ᶠ y in 𝓝 (axes j (axes i (g x))), _
    rw [d.self_of_nhds.2]
    filter_upwards [a,c.eventually d] with y hy t
    exact ⟨t.1.comp _ hy.1,hy.2.1,(congrArg (axes j) t.2).trans hy.2.2⟩
  · have t : Tendsto (axes i) (𝓝 (g x)) (𝓝 x) := by
      simpa only [d.self_of_nhds.2] using (axes i).continuous.tendsto (g x)
    filter_upwards [e,t.eventually b] with z hz v
    intro m
    exact (congrArg g (v (show g (axes i z) ∈ X by rw [hz m]; exact m))).trans (hz m)

-- Descend inside a smooth containing graph, not necessarily a component.
-- If there were no such graph, differentiation would preserve vanishing
-- on the patch, and every local defining equation would have zero Taylor series.
lemma regular_accumulates (a : EquationsAt p X) (m : p ∈ X) : p ∈ closure (Reg X) := by
  induction n generalizing p X with
  | zero =>
    exact subset_closure ⟨0,p185_l20 m (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)⟩
  | succ n ih =>
    rw [mem_closure_iff]
    intro W w v
    by_contra no
    obtain ⟨V,F,o,t,d,e⟩ := a
    let D := V ∩ W
    have u : IsOpen D := o.inter w
    have b : p ∈ D := ⟨t,v⟩
    have descent {g : Space (n+1) → ℂ} (h : definition_1_1_2 D g)
        (z : ∀ x ∈ D, x ∈ X → g x = 0) (i : Fin (n+1)) (q) (l : q ∈ D) (s : q ∈ X) :
        p015_l05 i g q = 0 := by
      by_contra ne
      have chart : GraphAt {x | g x = 0} q n :=
        from_axis_graph (graph_of_auxiliary u h h l (z q l s) (fun _ _ => id)
          (fun _ _ => Iff.rfl) ne)
      obtain ⟨_,j,G,c,r⟩ := chart
      let x := axes j q
      have eq : G x = q := r.self_of_nhds (z q l s)
      have lim : Tendsto G (𝓝 x) (𝓝 q) := by
        simpa only [eq] using (show ContinuousAt G x from c.self_of_nhds.1.continuousAt).tendsto
      have hq : EquationsAt q X := ⟨V,F,o,l.1,d,e⟩
      have pull : EquationsAt x (G ⁻¹' X) := pull_equations (by rw [eq]; exact hq)
        (c.mono fun _ y => y.1)
      have mem : x ∈ G ⁻¹' X := by rw [mem_preimage,eq]; exact s
      have rich := ih pull mem
      have recov : ∀ᶠ y in 𝓝 q, y ∈ X → G (axes j y) = y :=
        ((u.eventually_mem l).and r).mono fun y y' m => y'.2 (z y y'.1 m)
      obtain ⟨y,⟨a',h',r'⟩,k,B⟩ := mem_closure_iff_nhds.mp rich _
        (c.eventually_nhds.and (lim.eventually ((w.eventually_mem l.2).and recov.eventually_nhds)))
      exact no ⟨G y,h',k,lift_chart (i := j) (a'.mono fun _ t => ⟨t.1,t.2.2⟩) r' B⟩
    have whole : X ∈ 𝓝 p := by
      obtain ⟨s,sp,t⟩ := Metric.mem_nhds_iff.mp (u.mem_nhds b)
      filter_upwards [ball_mem_nhds p sp] with x hx
      refine (e x (t hx).1).mpr fun f i => ?_
      have hol := of_joint u ((d f i).mono inter_subset_left)
      have vanish (L : List (Fin (n+1))) : definition_1_1_2 D (L.foldr p015_l05 f) ∧
          ∀ y ∈ D, y ∈ X → L.foldr p015_l05 f y = 0 := by
        induction L with
        | nil => exact ⟨hol,fun y hy t => (e _ hy.1).mp t f i⟩
        | cons j L h => exact ⟨partial_holo u h.1 j,descent h.1 h.2 j⟩
      have coeff : p022_l31 f p = 0 := by
        funext α
        simp [p022_l31,p018_l62,(vanish (word α)).2 _ b m]
      have zero : EqOn f 0 (ball p s) := by
        refine Chapter03.extend_germ ⟨isOpen_ball,isConnected_ball sp⟩
          ((joint u hol).mono t) (differentiableOn_const 0) (mem_ball_self sp) ?_
        have df : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ f y :=
          (u.eventually_mem b).mono fun _ j => (joint u hol).differentiableAt (u.mem_nhds j)
        filter_upwards [expands_taylor df] with y j
        simpa [coeff,p019_l30] using j.tsum_eq.symm
      exact zero hx
    exact no ⟨p,v,n+1,interior_chart whole⟩

theorem lemma_6_5_10_nonempty (a : Subvariety U X) (m : X.Nonempty) :
    (Reg X).Nonempty ∧ IsOpen {z : X | z.val ∈ Reg X} ∧ X ⊆ closure (Reg X) := by
  have h : X ⊆ closure (Reg X) := fun _ t => regular_accumulates (a.2.2 _ (a.2.1 t)) t
  exact ⟨closure_nonempty_iff.mp (m.mono h),p185_l19 X,h⟩
abbrev DenseRegularPartOfNonemptyVariety := @lemma_6_5_10_nonempty

theorem p186_l32 (a : EquationsAt p X) (m : p ∈ X) : ∃! k, LocalDimension X p k := by
  let S (k : ℕ) := {z | GraphAt X z k}
  have e : Reg X = ⋃ k ≤ n, S k := by
    ext z
    simp only [Reg,p185_l14,S,mem_setOf_eq,mem_iUnion]
    exact ⟨fun ⟨k,h⟩ => ⟨k,dimension_bound h,h⟩,fun ⟨k,_,h⟩ => ⟨k,h⟩⟩
  have b := regular_accumulates a m
  rw [e,closure_iUnion₂_le_nat] at b
  obtain ⟨i,t⟩ := mem_iUnion.mp b
  obtain ⟨_,u⟩ := mem_iUnion.mp t
  have l : BddAbove {j | p ∈ closure (S j)} := by
    refine ⟨n,fun j h => ?_⟩
    obtain ⟨_,w⟩ := closure_nonempty_iff.mp (show (closure (S j)).Nonempty from ⟨p,h⟩)
    exact dimension_bound w
  obtain ⟨k,r⟩ := l.exists_isGreatest_of_nonempty ⟨i,u⟩
  exact ⟨k,⟨m,r⟩,fun _ h => h.2.unique r⟩
abbrev LocalDimensionAttained := @p186_l32

theorem p186_l40 (a : Subvariety U X) (m : X.Nonempty) : ∃! k, GlobalDimension X k := by
  obtain ⟨p,i,t⟩ := (lemma_6_5_10_nonempty a m).1
  have b : BddAbove {j | ∃ z, GraphAt X z j} :=
    ⟨n,fun _ ⟨_,v⟩ => dimension_bound v⟩
  obtain ⟨k,r⟩ := b.exists_isGreatest_of_nonempty ⟨i,p,t⟩
  exact ⟨k,r,fun _ h => IsGreatest.unique h r⟩
abbrev GlobalDimensionAttained := @p186_l40

theorem theorem_6_5_11_topology (a : Subvariety U X) :
    IsClosed {z : X | z.val ∈ Sing X} ∧ IsNowhereDense {z : X | z.val ∈ Sing X} := by
  have eq : {z : X | z.val ∈ Sing X}ᶜ = {z : X | z.val ∈ Reg X} := by
    ext z; simp [Sing,p185_l15,z.property]
  rw [isClosed_isNowhereDense_iff_compl,eq]
  refine ⟨p185_l19 X,fun z => closure_subtype.mpr ?_⟩
  apply closure_mono _ (regular_accumulates (a.2.2 _ (a.2.1 z.property)) z.property)
  rintro y ⟨k,h⟩
  exact ⟨⟨y,h.1⟩,⟨k,h⟩,rfl⟩
abbrev SingularLocusRelativelyNowhereDense := @theorem_6_5_11_topology

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
