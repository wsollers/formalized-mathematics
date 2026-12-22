import Kinsey.TopologyOfSurfaces.Chapter03.Twist
import Kinsey.TopologyOfSurfaces.Chapter03.Collapse
import Kinsey.TopologyOfSurfaces.Chapter01.Pieces
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Function Metric Topology
noncomputable section

theorem figure_4_6 :
    (∀ x y, collapse x = collapse y ↔ sameAfterCollapse x y) ∧
    Nonempty (Quotient (Setoid.ker collapse) ≃ₜ Chapter01.Globe) :=
  exercise_3_33_3
abbrev NoOneCellsNeededOnSphere := figure_4_6

/-- Select representatives of oriented sides and vertices in the disjoint
union `P` of planar pieces. Isolated segments are allowed. -/
structure p067_l35 (P E V : Type*) [TopologicalSpace P] where
  side : E → unitInterval → P
  parametrized : ∀ i, IsEmbedding (side i)
  vertex : V → P
  initial : ∀ i, ∃ v, side i 0 = vertex v
  terminal : ∀ i, ∃ v, side i 1 = vertex v
  matchEdges : Setoid E
  matchVertices : Setoid V
abbrev PlanarInstructions := p067_l35

variable {P E V : Type*} [TopologicalSpace P]

def identifications (d : PlanarInstructions P E V) (x y : P) : Prop :=
  (∃ i j t, d.matchEdges.r i j ∧ x = d.side i t ∧ y = d.side j t) ∨
  (∃ v w, d.matchVertices.r v w ∧ x = d.vertex v ∧ y = d.vertex w)

abbrev p065_l07 (d : PlanarInstructions P E V) :=
  Quotient (Relation.EqvGen.setoid (identifications d))
abbrev AssembledDiagram := @p065_l07

theorem p066_l18 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ unitInterval) (f : B ≃ₜ unitInterval) :
    ∃! h : A ≃ₜ B, ∀ a, f (h a) = e a := by
  refine ⟨e.trans f.symm, fun a => f.apply_symm_apply _, fun g hg => ?_⟩
  ext a
  exact f.injective ((hg a).trans (f.apply_symm_apply _).symm)
abbrev UniqueMatchingParameter := @p066_l18

theorem p067_l14 {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hc : Continuous f)
    (hs : Surjective f) : IsQuotientMap f :=
  IsQuotientMap.of_surjective_continuous hs hc
abbrev CompactAssemblyHasRelativeTopology := @p067_l14

theorem p066_l10 {A X : Type*} [MetricSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] {f : A → X} (hf : Continuous f)
    (hs : Surjective f) (x : A) (U : Set X) :
    U ∈ 𝓝 (f x) ↔ ∀ y, f y = f x → ∃ r > 0, ball y r ⊆ f ⁻¹' U :=
  model_nhds hf hs x U
abbrev PatchesAtAllRepresentatives := @p066_l10

theorem figure_4_9 :
    let join : (Fin 3 × unitInterval) ⊕ unitInterval → unitInterval × unitInterval :=
      Sum.elim (fun p => (p.2,1)) (fun t => (t,t))
    (∀ t, join ⁻¹' {(t,1)} = Set.range (fun i => Sum.inl (i,t)) ∪
      {x | t = 1 ∧ x = .inr 1}) := by
  intro join t
  ext x
  cases x with
  | inl p => simp [join,Prod.ext_iff]; exact eq_comm
  | inr s => simp [join,Prod.ext_iff]; grind
abbrev ThreeEdgeCopiesAndFourthUpperEndpoint := figure_4_9

theorem p078_l02 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : P → X} {g : P → Y} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ p q, f p = f q ↔ g p = g q) : Nonempty (X ≃ₜ Y) := by
  have e : Setoid.ker f = Setoid.ker g := Setoid.ext h
  have k := quotientModel hf
  rw [e] at k
  exact ⟨k.symm.trans (quotientModel hg)⟩
abbrev ReassemblingTheSameIdentifications := @p078_l02

theorem figure_4_12 :
    (∀ p q, cylinderMap p = cylinderMap q ↔ ends p.1 q.1 ∧ p.2 = q.2) ∧
    Nonempty (Quotient (Setoid.ker cylinderMap) ≃ₜ Cylinder) :=
  figure_3_8
abbrev ParallelSeamsGiveCylinder := figure_4_12

def torusMap : Square → Torus := Prod.map loopMap loopMap

lemma torus_surj : Surjective torusMap := by
  rintro ⟨x,y⟩
  obtain ⟨s,rfl⟩ := loop_surj x
  obtain ⟨t,rfl⟩ := loop_surj y
  exact ⟨(s,t),rfl⟩

theorem figure_4_13 :
    (∀ p q, torusMap p = torusMap q ↔ ends p.1 q.1 ∧ ends p.2 q.2) ∧
    Nonempty (Quotient (Setoid.ker torusMap) ≃ₜ Torus) := by
  refine ⟨fun p q => ?_,⟨compactModel (loop_cont.prodMap loop_cont) torus_surj⟩⟩
  change (loopMap p.1,loopMap p.2) = (loopMap q.1,loopMap q.2) ↔ _
  rw [Prod.mk.injEq,loop_ker,loop_ker]
abbrev TwoParallelPairingsGiveTorus := figure_4_13

theorem figure_4_15 :
    (∀ p q, mobiusMap p = mobiusMap q ↔ twist p q) ∧
    Nonempty (Quotient (Setoid.ker mobiusMap) ≃ₜ MobiusBand) :=
  exercise_3_33_2
abbrev SingleTwistGivesMobius := figure_4_15

theorem p069_l05 :
    (∃ c : Square → Bool, Continuous c ∧ ∀ t, c (0,t) = c (1,t)) ∧
    ¬ ∃ c : Square → Bool, Continuous c ∧ ∀ t, c (0,t) = !(c (1,unitInterval.symm t)) := by
  refine ⟨⟨fun _ => true,continuous_const,fun _ => rfl⟩,?_⟩
  rintro ⟨c,hc,hs⟩
  have e : c (0,0) = c (1,unitInterval.symm 0) :=
    PreconnectedSpace.constant inferInstance hc
  have h := hs 0
  rw [← e] at h
  revert h
  cases c (0,0) <;> simp
abbrev SideTransportHasNoFixedChoice := p069_l05

end
end Kinsey.TopologyOfSurfaces.Chapter04
