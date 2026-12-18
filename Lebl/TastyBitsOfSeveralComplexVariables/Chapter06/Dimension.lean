import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Varieties
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Rank

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Function Chapter01
open scoped Topology
variable {n k l : ℕ} {X Y : Set (Space n)} {p : Space n}

def p184_l65 (D : Set (Space k)) (f : Space k → Space l) :=
  {z : Space k × Space l | z.1 ∈ D ∧ z.2 = f z.1}
abbrev MappingGraph := @p184_l65

def axes (i : Fin k ↪ Fin n) : Space n →L[ℂ] Space k :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i j)

-- Choosing the free coordinates, in order, leaves exactly n-k dependent
-- coordinates. The graph map includes the free coordinates themselves.
def definition_6_5_5 (X : Set (Space n)) (p : Space n) (k : ℕ) :=
  p ∈ X ∧ ∃ (i : Fin k ↪ Fin n) (g : Space k → Space n),
    (∀ᶠ x in 𝓝 (axes i p), DifferentiableAt ℂ g x ∧ g x ∈ X ∧ axes i (g x) = x) ∧
    ∀ᶠ z in 𝓝 p, z ∈ X → g (axes i z) = z
abbrev GraphAt (X : Set (Space n)) (p : Space n) k := definition_6_5_5 X p k

def p185_l12 (X : Set (Space n)) (k : ℕ) := ∀ p ∈ X, GraphAt X p k
abbrev ComplexSubmanifold := @p185_l12

def p185_l14 (X : Set (Space n)) := {p | ∃ k, GraphAt X p k}
abbrev Reg (X : Set (Space n)) := p185_l14 X

def p185_l15 (X : Set (Space n)) := X \ Reg X
abbrev Sing (X : Set (Space n)) := p185_l15 X

theorem p185_l17 (h : GraphAt X p k) : ∀ᶠ z in 𝓝 p, z ∈ X → GraphAt X z k := by
  obtain ⟨_,i,g,d,e⟩ := h
  filter_upwards [(axes i).continuous.continuousAt.eventually d.eventually_nhds,
    e.eventually_nhds] with _ u v using fun t => ⟨t,i,g,u,v⟩
abbrev NearbyRegularDimension := @p185_l17

theorem p185_l19 (X : Set (Space n)) : IsOpen {x : X | x.val ∈ Reg X} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨k,h⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually (p185_l17 h)] with y hy
  exact ⟨k,hy y.property⟩
abbrev RelativeRegularOpenness := @p185_l19

theorem p185_l20 (m : p ∈ X) (h : ∀ᶠ x in 𝓝 p, x ∈ X → x = p) : GraphAt X p 0 := by
  refine ⟨m,⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun _ => p,Eventually.of_forall fun x =>
    ⟨differentiableAt_const _,m,Subsingleton.elim _ _⟩,h.mono fun _ e t => (e t).symm⟩
abbrev IsolatedRegular := @p185_l20

theorem example_6_5_6 (n : ℕ) : p185_l12 (univ : Set (Space n)) n ∧
    Reg (univ : Set (Space n)) = univ ∧ Sing (univ : Set (Space n)) = ∅ := by
  have h : p185_l12 (univ : Set (Space n)) n := fun p m =>
    ⟨m,Embedding.refl _,id,Eventually.of_forall (fun _ => ⟨differentiableAt_id,trivial,rfl⟩),
      Eventually.of_forall fun _ _ => rfl⟩
  have e : Reg (univ : Set (Space n)) = univ := eq_univ_of_forall fun _ => ⟨n,h _ trivial⟩
  exact ⟨h,e,by rw [Sing,p185_l15,e,diff_self]⟩
abbrev AmbientRegular := example_6_5_6

theorem example_6_5_6_surface :
    p185_l12 {z : Space 3 | z 2 = z 0 ^ 2 - z 1 ^ 2} 2 := by
  let i : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let g : Space 2 → Space 3 := fun z => ![z 0,z 1,z 0 ^ 2 - z 1 ^ 2]
  have d : Differentiable ℂ g := differentiable_pi.mpr fun j => by
    fin_cases j <;> simp [g] <;> fun_prop
  intro p m
  refine ⟨m,i,g,Eventually.of_forall (fun y => ⟨d _,rfl,?_⟩),Eventually.of_forall ?_⟩
  · funext j; fin_cases j <;> rfl
  · intro z hz; funext j; fin_cases j
    · rfl
    · rfl
    · exact Eq.symm hz
abbrev SaddleSurface := example_6_5_6_surface

lemma dimension_bound (h : GraphAt X p k) : k ≤ n := by
  obtain ⟨_,i,_⟩ := h
  simpa using Fintype.card_le_of_injective i i.injective

lemma chart_dimension_le (h : GraphAt X p k) (t : GraphAt X p l) : k ≤ l := by
  obtain ⟨m,i,g,d,e⟩ := h
  obtain ⟨_,j,f,a,b⟩ := t
  let A := (axes j) ∘ g
  let B := (axes i) ∘ f
  let x := axes i p
  have v : g x = p := e.self_of_nhds m
  have r : A x = axes j p := congrArg (axes j) v
  have u : Tendsto g (𝓝 x) (𝓝 p) := by
    simpa only [x,e.self_of_nhds m] using d.self_of_nhds.1.continuousAt.tendsto
  have c : B ∘ A =ᶠ[𝓝 x] id := by
    filter_upwards [d,u.eventually b] with y hy by'
    exact (congrArg (axes i) (by' hy.2.1)).trans hy.2.2
  have da : DifferentiableAt ℂ A x := (axes j).differentiableAt.comp _ d.self_of_nhds.1
  have db : DifferentiableAt ℂ B (A x) := by
    rw [r]; exact (axes i).differentiableAt.comp _ a.self_of_nhds.1
  have eq := (db.hasFDerivAt.comp _ da.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq c)
  have inj : Injective (fderiv ℂ A x) := by
    intro y z he
    have inv (w : Space k) : fderiv ℂ B (A x) (fderiv ℂ A x w) = w :=
      DFunLike.congr_fun eq w
    exact (inv y).symm.trans ((congrArg _ he).trans (inv z))
  simpa [Space,p013_l04,Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ A x).toLinearMap) inj

theorem exercise_6_5_6 (h : GraphAt X p k) (t : GraphAt X p l) : k = l :=
  le_antisymm (chart_dimension_le h t) (chart_dimension_le t h)
abbrev UniqueRegularDimension := @exercise_6_5_6

def definition_6_5_7 (X : Set (Space n)) (p : Space n) (k : ℕ) :=
  p ∈ X ∧ IsGreatest {l | p ∈ closure {q | GraphAt X q l}} k
abbrev LocalDimension := @definition_6_5_7

def p186_l39 (X : Set (Space n)) (k : ℕ) := IsGreatest {l | ∃ q, GraphAt X q l} k
abbrev GlobalDimension := @p186_l39

def p186_l44 (X : Set (Space n)) (k : ℕ) := ∀ p ∈ Reg X, GraphAt X p k
abbrev PureDimension := @p186_l44

def p186_l45 (p : Space n) (X : Set (Space n)) (k : ℕ) :=
  ∃ V Y, p ∈ V ∧ Subvariety V Y ∧ Y =ᶠ[𝓝 p] X ∧ p186_l44 Y k
abbrev PureGerm := @p186_l45

def p186_l47 (X : Set (Space n)) (c : ℕ) := ∃ k, p186_l39 X k ∧ n = k + c
abbrev Codimension := @p186_l47

theorem p186_l28 (h : GraphAt X p k) : definition_6_5_7 X p k := by
  refine ⟨h.1,subset_closure h,?_⟩
  intro l hl
  obtain ⟨q,hq,eq⟩ := mem_closure_iff_nhds.mp hl _ (p185_l17 h)
  exact chart_dimension_le eq (hq eq.1)
abbrev LocalDimensionAtRegular := @p186_l28

lemma graph_germ (e : X =ᶠ[𝓝 p] Y) (h : GraphAt X p k) : GraphAt Y p k := by
  obtain ⟨m,i,g,d,f⟩ := h
  have t : Tendsto g (𝓝 (axes i p)) (𝓝 p) := by
    simpa only [f.self_of_nhds m] using d.self_of_nhds.1.continuousAt.tendsto
  refine ⟨Eq.mp e.self_of_nhds m,i,g,?_,?_⟩
  · filter_upwards [d,t.eventually e] with x hx a using ⟨hx.1,Eq.mp a hx.2.1,hx.2.2⟩
  · filter_upwards [f,e] with x hx a using fun b => hx (Eq.mpr a b)

theorem p186_l37 (e : X =ᶠ[𝓝 p] Y) :
    definition_6_5_7 X p k ↔ definition_6_5_7 Y p k := by
  have s : {l | p ∈ closure {q | GraphAt X q l}} = {l | p ∈ closure {q | GraphAt Y q l}} := by
    ext l
    simp only [mem_setOf_eq,mem_closure_iff_nhds]
    constructor <;> intro h V hv
    · obtain ⟨q,⟨a,b⟩,c⟩ := h _ (inter_mem hv e.eventually_nhds)
      exact ⟨q,a,graph_germ b c⟩
    · obtain ⟨q,⟨a,b⟩,c⟩ := h _ (inter_mem hv e.symm.eventually_nhds)
      exact ⟨q,a,graph_germ b c⟩
  unfold definition_6_5_7
  rw [s]
  exact and_congr (iff_of_eq e.self_of_nhds) Iff.rfl
abbrev DimensionGermInvariant := @p186_l37

theorem exercise_6_5_9 (c : IsConnected (Reg X)) : ∃ k, p186_l44 X k := by
  obtain ⟨p,k,h⟩ := c.nonempty
  let U := interior {q | q ∈ X → GraphAt X q k}
  let V := interior {q | q ∈ X → ¬ GraphAt X q k}
  have b {q} (m : q ∈ Reg X) (t : ¬ GraphAt X q k) : q ∈ V := by
    obtain ⟨l,a⟩ := m
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [p185_l17 a] with z hz
    exact fun r u => t ((exercise_6_5_6 (hz r) u) ▸ a)
  have a : Reg X ⊆ U ∪ V := by
    intro q m
    by_cases t : GraphAt X q k
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (p185_l17 t))
    · exact Or.inr (b m t)
  refine ⟨k,fun q m => ?_⟩
  by_contra t
  obtain ⟨z,⟨l,r⟩,u,v⟩ := c.isPreconnected U V isOpen_interior isOpen_interior a
    ⟨p,⟨k,h⟩,mem_interior_iff_mem_nhds.mpr (p185_l17 h)⟩ ⟨q,m,b m t⟩
  exact interior_subset v r.1 (interior_subset u r.1)
abbrev ConnectedRegularIsPure := @exercise_6_5_9

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
