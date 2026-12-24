import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularLocus
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Sheets

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function
open scoped Topology
variable {n m : ℕ}

namespace SheetSelection

def base : Space (n+1) →L[ℂ] Space n :=
  axes ⟨Fin.succ,Fin.succ_injective n⟩

def graph (α : Space n → ℂ) (x : Space n) : Space (n+1) :=
  Fin.cons (α x) x

@[simp] lemma project (α : Space n → ℂ) (x : Space n) :
    base (graph α x) = x := by
  funext i
  change graph α x i.succ = _
  simp [graph]

@[simp] lemma height (α : Space n → ℂ) (x : Space n) :
    graph α x 0 = α x := rfl

lemma graph_diff {V : Set (Space n)} {α : Space n → ℂ} (h : DifferentiableOn ℂ α V) :
    DifferentiableOn ℂ (graph α) V := by
  apply differentiableOn_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ j =>
    simp [graph]
    fun_prop

/-- A chart of the full base dimension contained in a single sheet
covers an open piece of that sheet by the holomorphic inverse theorem. -/
lemma openPiece {X : Set (Space (n+1))} {p : Space (n+1)}
    {A : Set (Space (n+1))} {α : Space n → ℂ}
    (chart : GraphAt X p n) (near : A ∈ 𝓝 p)
    (single : ∀ z ∈ A, z ∈ X → graph α (base z) = z) :
    ∃ W, IsOpen W ∧ W.Nonempty ∧ W ⊆ base '' A ∧ MapsTo (graph α) W X := by
  obtain ⟨member,i,g,hol,left⟩ := chart
  let x := axes i p
  have gx : g x = p := left.self_of_nhds member
  have lim : Tendsto g (𝓝 x) (𝓝 p) := by
    rw [← gx] -- use continuity at the chart center
    exact hol.self_of_nhds.1.continuousAt
  obtain ⟨S,subset,o,inS⟩ := mem_nhds_iff.mp (hol.and (lim.eventually near))
  let F := base ∘ g
  have diff : definition_1_3_4 S F := by
    apply (map_iff o).mpr
    intro y hy
    exact (base.differentiableAt.comp y (subset hy).1.1).differentiableWithinAt
  have inj : InjOn F S := by
    intro y hy z hz e
    have recover (w) (a : w ∈ S) : axes i (graph α (F w)) = w := by
      rw [show graph α (F w) = g w from single _ (subset a).2 (subset a).1.2.1]
      exact (subset a).1.2.2
    rw [← recover y hy,e,recover z hz]
  obtain ⟨V,W,G,_,w,_,image,sub,_,_,_,back,_,right⟩ :=
    exercise_1_3_6 o diff inS (theorem_1_6_6 o diff inj x inS)
  refine ⟨W,w,⟨_,image⟩,?_,?_⟩
  · intro y hy
    exact ⟨g (G y),(subset (sub (back hy))).2,right hy⟩
  · intro y hy
    have good := subset (sub (back hy))
    have eq : graph α y = g (G y) :=
      (congrArg (graph α) (right hy).symm).trans (single _ good.2 good.1.2.1)
    exact eq.symm ▸ good.1.2.1


variable {X Ω : Set (Space (n+1))} {D : Set ℂ} {U : Set (Space n)}
  {α : Space n → ℂ} {T : Set ℂ} {V : Set (Space n)} {p : Space (n+1)}

def tube (V : Set (Space n)) (T : Set ℂ) := {z : Space (n+1) | base z ∈ V ∧ z 0 ∈ T}

lemma openTube (v : IsOpen V) (t : IsOpen T) : IsOpen (tube V T) :=
  (v.preimage base.continuous).inter (t.preimage (continuous_apply 0))

/-- A sheet meeting a pure hypersurface fills out by the identity theorem.
The regular point used here may be different from the given point. -/
lemma wholeSheet (variety : Subvariety Ω X) (pure : p186_l44 X n)
    (v : Chapter00.Domain V) (t : IsOpen T) (d : DifferentiableOn ℂ α V)
    (ambient : MapsTo (graph α) V Ω) (single : ∀ z ∈ tube V T, z ∈ X → graph α (base z) = z)
    (inTube : p ∈ tube V T) (member : p ∈ X) : MapsTo (graph α) V X := by
  have accum := regular_accumulates (variety.2.2 p (variety.2.1 member)) member
  obtain ⟨q,hq,reg⟩ := mem_closure_iff.mp accum _ (openTube v.1 t) inTube
  obtain ⟨W,w,ne,sub,mapping⟩ :=
    openPiece (pure q reg) ((openTube v.1 t).mem_nhds hq) single
  apply exercise_6_5_5 v (graph_diff d) ambient variety w ne _ mapping
  intro y hy
  obtain ⟨z,hz,rfl⟩ := sub hy
  exact hz.1

lemma regularSheet (v : Chapter00.Domain V) (t : IsOpen T) (d : DifferentiableOn ℂ α V)
    (single : ∀ z ∈ tube V T, z ∈ X → graph α (base z) = z)
    (inTube : p ∈ tube V T) (member : p ∈ X) (full : MapsTo (graph α) V X) :
    GraphAt X p n := by
  refine ⟨member,⟨Fin.succ,Fin.succ_injective n⟩,graph α,?_,?_⟩
  · filter_upwards [v.1.mem_nhds inTube.1] with y hy
    exact ⟨(graph_diff d).differentiableAt (v.1.mem_nhds hy),full hy,project α y⟩
  · filter_upwards [(openTube v.1 t).mem_nhds inTube] with z hz
    exact single z hz


def selected (X : Set (Space (n+1))) (U : Set (Space n)) (D : Set ℂ)
    (p : Space (n+1)) := connectedComponentIn (X ∩ tube U D) p

def values (C : Set (Space (n+1))) (x : Space n) := {t : ℂ | Fin.cons t x ∈ C}

lemma fillComponent (variety : Subvariety Ω X) (pure : p186_l44 X n)
    (v : Chapter00.Domain V) (t : IsOpen T) (d : DifferentiableOn ℂ α V)
    (ambient : MapsTo (graph α) V Ω) (inside : MapsTo (graph α) V (tube U D))
    (single : ∀ z ∈ tube V T, z ∈ X → graph α (base z) = z)
    {q} (inTube : q ∈ tube V T) (member : q ∈ selected X U D p) :
    MapsTo (graph α) V (selected X U D p) ∧ GraphAt X q n := by
  have inX := (connectedComponentIn_subset _ _ member).1
  have full := wholeSheet variety pure v t d ambient single inTube inX
  refine ⟨?_,regularSheet v t d single inTube inX full⟩
  have connected := v.2.isPreconnected.image (graph α) (graph_diff d).continuousOn
  have belongs : q ∈ graph α '' V := ⟨base q,inTube.1,single q inTube inX⟩
  have sub : graph α '' V ⊆ X ∩ tube U D := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨full hy,inside hy⟩
  unfold selected
  rw [connectedComponentIn_eq member]
  exact mapsTo_iff_image_subset.mpr (connected.subset_connectedComponentIn belongs sub)

def ordered (C : Set (Space (n+1))) (V : Set (Space n)) (k : ℕ) :=
  ∃ β : Fin k → Space n → ℂ, (∀ i, DifferentiableOn ℂ (β i) V) ∧
    ∀ y ∈ V, Injective (fun i => β i y) ∧ values C y = range (fun i => β i y)

lemma ordered_count {C : Set (Space (n+1))} {k : ℕ} {x : Space n}
    (ord : ordered C V k) (inV : x ∈ V) : (values C x).ncard = k := by
  obtain ⟨β,_,e⟩ := ord
  rw [(e _ inV).2,Set.ncard_range_of_injective (e _ inV).1,Nat.card_fin]

lemma reconstruct {z : Space (n+1)} (e : z 0 = α (base z)) :
    graph α (base z) = z := by
  funext i
  cases i using Fin.cases with
  | zero => exact e.symm
  | succ j => simp [graph]; rfl


variable {F : Space n × ℂ → ℂ}

lemma localOrder (variety : Subvariety Ω X) (pure : p186_l44 X n)
    (u : IsOpen U) (d : IsOpen D) (ambient : tube U D ⊆ Ω)
    (h : DifferentiableOn ℂ F (U ×ˢ D))
    (cut : ∀ z ∈ tube U D, z ∈ X → F (base z,z 0) = 0)
    (count : ∀ x ∈ U, (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = m)
    (p : Space (n+1)) {x} (hx : x ∈ U) :
    ∃ V, Chapter00.Domain V ∧ x ∈ V ∧ V ⊆ U ∧
      ordered (selected X U D p) V (values (selected X U D p) x).ncard ∧
      ∀ q ∈ selected X U D p, base q ∈ V → GraphAt X q n := by
  classical
  obtain ⟨V,T,α,k,g,v,a,sub,apart,roots,data⟩ := exercise_6_3_2 u d h hx count
  let C := selected X U D p
  have diff (i) := (data i).2.2.2.1
  have position (i) {y} (hy : y ∈ V) : graph (α i) y ∈ tube V (T i) :=
    ⟨by simpa using hy,(data i).2.2.1 hy⟩
  have inside (i) : tube V (T i) ⊆ tube U D :=
    fun _ hz => ⟨sub hz.1,(data i).2.1 hz.2⟩
  have single (i) : ∀ z ∈ tube V (T i), z ∈ X → graph (α i) (base z) = z := by
    intro z hz member
    obtain ⟨_,ne,e⟩ := (data i).2.2.2.2.2 _ hz.1 _ hz.2
    rw [cut _ (inside i hz) member] at e
    exact reconstruct (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_left ne)))
  have fill (i) {q} (inTube : q ∈ tube V (T i)) (member : q ∈ C) :
      MapsTo (graph (α i)) V C ∧ GraphAt X q n := by
    have stays : MapsTo (graph (α i)) V (tube U D) := fun _ hy => inside i (position i hy)
    exact fillComponent variety pure v (data i).1 (diff i) (stays.mono_right ambient) stays
      (single i) inTube member
  have onSheet {q} (member : q ∈ C) (atBase : base q ∈ V) :
      ∃ i, q ∈ tube V (T i) ∧ q 0 = α i (base q) := by
    obtain ⟨mq,hq⟩ := connectedComponentIn_subset _ _ member
    have root : q 0 ∈ p176_l46 D (fun t => F (base q,t)) := ⟨hq.2,cut _ hq mq⟩
    rw [roots _ atBase] at root
    obtain ⟨i,hi⟩ := root
    exact ⟨i,⟨atBase,hi ▸ (data i).2.2.1 atBase⟩,hi.symm⟩
  let I := {i : Fin m | graph (α i) x ∈ C}
  let r := Fintype.card I
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  have ord : ordered C V r := by
    refine ⟨fun j => α (e j),fun j => diff _,?_⟩
    intro y hy
    constructor
    · intro j l eq
      change α (e j) y = α (e l) y at eq
      apply e.injective
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) ((data (e j)).2.2.1 hy)
        (eq.symm ▸ (data (e l)).2.2.1 hy)
    · ext t
      constructor
      · intro ht
        let q : Space (n+1) := Fin.cons t y
        have proj : base q = y := project (fun _ => t) y
        obtain ⟨i,belongs,eq⟩ := onSheet (q := q) ht (proj.symm ▸ hy)
        have mem : i ∈ I := (fill i belongs ht).1 a
        obtain ⟨j,ej⟩ := e.surjective ⟨i,mem⟩
        refine ⟨j,?_⟩
        change α (e j) y = t
        rw [ej]
        rw [proj] at eq
        exact eq.symm
      · rintro ⟨j,rfl⟩
        exact (fill (e j) (position _ a) (e j).property).1 hy
  refine ⟨V,v,a,sub,?_,?_⟩
  · rw [ordered_count ord a]
    exact ord
  · intro q mq hv
    obtain ⟨i,tq,_⟩ := onSheet mq hv
    exact (fill i tq mq).2


end SheetSelection

open SheetSelection

/-- Theorem 6.6.1, component selection. Over the complement of the
discriminant every component has a positive constant sheet count.
The vertical coordinate is stored first. -/
theorem p188_l23 {Ω X : Set (Space (n+1))} {U : Set (Space n)} {D : Set ℂ}
    {F : Space n × ℂ → ℂ} {Δ : Space n → ℂ} {p : Space (n+1)}
    (variety : Subvariety Ω X) (pure : p186_l44 X n)
    (u : Chapter00.Domain U) (d : IsOpen D) (ambient : tube U D ⊆ Ω)
    (h : DifferentiableOn ℂ F (U ×ˢ D))
    (cut : ∀ z ∈ tube U D, z ∈ X → F (base z,z 0) = 0)
    (discr : p178_l09 U D F m Δ) (member : p ∈ X ∩ tube (regularSet U Δ) D) :
    let B := regularSet U Δ
    let C := selected X B D p
    C ⊆ {q | GraphAt X q n} ∧ ∃! k : ℕ, 0 < k ∧ ∀ x ∈ B,
      (values C x).ncard = k ∧ ∃ V, Chapter00.Domain V ∧ x ∈ V ∧ V ⊆ B ∧ ordered C V k := by
  intro B C
  have hol := of_joint u.1 discr.1
  have op := (p041_l37 u hol discr.2.1).1
  have count (x) (hx : x ∈ B) : (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = m :=
    ⟨(discr.2.2 x hx.1).1,(discr.2.2 x hx.1).2.1 hx.2⟩
  have loc {x} (hx : x ∈ B) := localOrder (U := B) (F := F) variety pure op d
    (fun _ hz => ambient ⟨hz.1.1,hz.2⟩) (h.mono (Set.prod_mono inter_subset_left Subset.rfl))
    (fun z hz => cut z ⟨hz.1.1,hz.2⟩) count p hx
  let number := fun x => (values C x).ncard
  have cont : ContinuousOn number B := by
    intro x hx
    obtain ⟨V,v,a,_,ord,_⟩ := loc hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr (continuousAt_const (y := number x))
    filter_upwards [v.1.mem_nhds a] with y hy
    exact (ordered_count ord hy).symm
  have same {x} (hx : x ∈ B) : number x = number (base p) :=
    (exercise_1_6_5 u hol).constant cont hx member.2.1
  constructor
  · intro q hq
    obtain ⟨V,_,a,_,_,reg⟩ := loc (connectedComponentIn_subset _ _ hq).2.1
    exact reg q hq a
  refine ⟨number (base p),⟨?_,?_⟩,fun k hk => (hk.2 _ member.2.1).1.symm⟩
  · obtain ⟨V,_,a,_,⟨β,_,eq⟩,_⟩ := loc member.2.1
    have mem : p 0 ∈ values C (base p) := by
      change graph (fun _ => p 0) (base p) ∈ C
      rw [reconstruct rfl]
      exact mem_connectedComponentIn member
    rw [(eq _ a).2] at mem
    obtain ⟨i,_⟩ := mem
    exact Nat.zero_lt_of_lt i.isLt
  · intro x hx
    obtain ⟨V,v,a,s,ord,_⟩ := loc hx
    rw [← same hx]
    exact ⟨rfl,V,v,a,s,ord⟩
abbrev ConstantComponentSheets := @p188_l23


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
