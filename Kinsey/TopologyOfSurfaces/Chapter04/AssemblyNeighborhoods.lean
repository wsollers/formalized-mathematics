import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams

/-!
Neighborhoods in a complex assembled from pieces (pages 60 and 61). If matched sides are glued
without stretching, then around every point one radius works for all the points that are glued to
it: the balls of that radius do not overlap, contain no further vertex, and together form an open
set of the complex.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Metric Topology Filter
noncomputable section

variable {P E V : Type*} [MetricSpace P]

/-- Sides meet only in vertices, and matched sides are glued without stretching. -/
structure Tidy (d : PlanarInstructions P E V) : Prop where
  corner : ∀ i t v, d.side i t = d.vertex v → t = 0 ∨ t = 1
  apart : ∀ i j s t, d.side i s = d.side j t → (i = j ∧ s = t) ∨ s = 0 ∨ s = 1
  even : ∀ i j s t, d.matchEdges.r i j → dist (d.side i s) (d.side i t) = dist (d.side j s) (d.side j t)

/-- Two points of the pieces give the same point of the complex. -/
abbrev Glued (d : PlanarInstructions P E V) (x y : P) : Prop :=
  Relation.EqvGen (identifications d) x y

def assembled (d : PlanarInstructions P E V) (x : P) : AssembledDiagram d := Quotient.mk _ x

/-- The balls of radius `r` around all points glued to `x`. -/
def patches (d : PlanarInstructions P E V) (x : P) (r : ℝ) : Set P := ⋃ y ∈ {y | Glued d x y}, ball y r

variable {d : PlanarInstructions P E V}

lemma assembled_iff {x y : P} : assembled d x = assembled d y ↔ Glued d x y := Quotient.eq

lemma glued_closed {S : Set P} (h : ∀ x y, identifications d x y → (x ∈ S ↔ y ∈ S)) {x y : P}
    (g : Glued d x y) : x ∈ S ↔ y ∈ S := by
  induction g with
  | rel _ _ k => exact h _ _ k
  | refl => rfl
  | symm _ _ _ k => exact k.symm
  | trans _ _ _ _ _ a b => exact a.trans b

private lemma tip_vertex (i : E) {t : unitInterval} (h : t = 0 ∨ t = 1) : d.side i t ∈ range d.vertex := by
  rcases h with rfl | rfl
  · obtain ⟨v,e⟩ := d.initial i; exact ⟨v,e.symm⟩
  · obtain ⟨v,e⟩ := d.terminal i; exact ⟨v,e.symm⟩

/-- An inner point of a side is glued exactly to the points with its parameter on matching sides. -/
lemma glued_side (hd : Tidy d) {i : E} {t : unitInterval} (ht : ¬ (t = 0 ∨ t = 1)) {y : P} :
    Glued d (d.side i t) y ↔ ∃ j, d.matchEdges.r i j ∧ y = d.side j t := by
  refine ⟨fun g => ?_,fun ⟨j,h,e⟩ => .rel _ _ (.inl ⟨i,j,t,h,rfl,e⟩)⟩
  refine (glued_closed (S := {y | ∃ j, d.matchEdges.r i j ∧ y = d.side j t}) ?_ g).mp
    ⟨i,d.matchEdges.refl i,rfl⟩
  have one {x y : P} {a b : E} {s : unitInterval} (m : d.matchEdges.r a b) (hx : x = d.side a s)
      (hy : y = d.side b s) (h : ∃ j, d.matchEdges.r i j ∧ x = d.side j t) :
      ∃ j, d.matchEdges.r i j ∧ y = d.side j t := by
    obtain ⟨j,hj,e⟩ := h
    rcases hd.apart j a t s (e.symm.trans hx) with ⟨rfl,rfl⟩ | k
    · exact ⟨b,d.matchEdges.trans hj m,hy⟩
    · exact absurd k ht
  rintro x y (⟨a,b,s,m,hx,hy⟩ | ⟨v,w,-,rfl,rfl⟩)
  · exact ⟨one m hx hy,one (d.matchEdges.symm m) hy hx⟩
  · exact iff_of_false (fun ⟨j,_,e⟩ => ht (hd.corner j t v e.symm)) fun ⟨j,_,e⟩ => ht (hd.corner j t w e.symm)

/-- Only vertices are glued to vertices. -/
lemma glued_vertex (hd : Tidy d) {x y : P} (g : Glued d x y) : x ∈ range d.vertex ↔ y ∈ range d.vertex := by
  refine glued_closed ?_ g
  rintro x y (⟨a,b,s,m,rfl,rfl⟩ | ⟨v,w,-,rfl,rfl⟩)
  · have k (i) : d.side i s ∈ range d.vertex ↔ s = 0 ∨ s = 1 :=
      ⟨fun ⟨v,e⟩ => hd.corner i s v e.symm,tip_vertex i⟩
    rw [k,k]
  · exact iff_of_true ⟨v,rfl⟩ ⟨w,rfl⟩

/-- A point on no side and at no vertex is glued to nothing else. -/
lemma glued_face {x y : P} (hs : ∀ i t, x ≠ d.side i t) (hv : x ∉ range d.vertex) (g : Glued d x y) :
    y = x := by
  refine (glued_closed (S := {x}) ?_ g).mp rfl
  rintro a b (⟨i,j,t,-,rfl,rfl⟩ | ⟨v,w,-,rfl,rfl⟩)
  · exact iff_of_false (fun h => hs i t h.symm) fun h => hs j t h.symm
  · exact iff_of_false (fun h => hv ⟨v,h⟩) fun h => hv ⟨w,h⟩

lemma glued_finite [Finite E] [Finite V] (hd : Tidy d) (x : P) : {y | Glued d x y}.Finite := by
  by_cases v : x ∈ range d.vertex
  · exact (finite_range d.vertex).subset fun y g => (glued_vertex hd g).mp v
  by_cases s : ∃ i t, x = d.side i t
  · obtain ⟨i,t,rfl⟩ := s
    have ht : ¬ (t = 0 ∨ t = 1) := fun h => v (tip_vertex i h)
    refine (finite_range fun j => d.side j t).subset fun y g => ?_
    obtain ⟨j,_,e⟩ := (glued_side hd ht).mp g
    exact ⟨j,e.symm⟩
  · push Not at s
    exact (finite_singleton x).subset fun y g => glued_face s v g

private lemma clear {ι : Type*} [Finite ι] {F : ι → Set P} (cF : ∀ i, IsClosed (F i)) {C : Set P}
    (fC : C.Finite) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ C, ∀ i, y ∉ F i → ∀ z ∈ F i, r ≤ dist z y := by
  refine (eventually_all_finite fC).mpr fun y _ => eventually_all.mpr fun i => ?_
  by_cases h : y ∈ F i
  · exact .of_forall fun _ n => absurd h n
  obtain ⟨ε,e0,he⟩ := Metric.isOpen_iff.mp (cF i).isOpen_compl y h
  filter_upwards [Ioc_mem_nhdsGT e0] with r hr _ z hz
  exact hr.2.trans (not_lt.mp fun l => he l hz)

/-- One small radius works for all points glued to `x`. -/
theorem common_radius [Finite E] [Finite V] (hd : Tidy d) (x : P) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), IsOpen (assembled d '' patches d x r) ∧
      assembled d ⁻¹' (assembled d '' patches d x r) = patches d x r ∧
      (∀ y y', Glued d x y → Glued d x y' → y ≠ y' → Disjoint (ball y r) (ball y' r)) ∧
      (∀ y, Glued d x y → ∀ v, d.vertex v ∈ ball y r → d.vertex v = y) ∧
      ∀ y, Glued d x y → ∀ i t, d.side i t ∈ ball y r → ∃ s, y = d.side i s := by
  have fC := glued_finite hd x
  haveI := fC.to_subtype
  have half : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_nhdsWithin_of_forall fun r h => by
      have : 0 < r := h
      exact mul_pos two_pos this⟩
    have : Tendsto (fun r : ℝ => 2*r) (𝓝 0) (𝓝 (2*0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [clear (F := fun i => range (d.side i))
      (fun i => (isCompact_range (d.parametrized i).continuous).isClosed) fC,
    clear (F := fun v => {d.vertex v}) (fun v => isClosed_singleton) fC,
    half.eventually (clear (F := fun y : {y | Glued d x y} => {y.val}) (fun v => isClosed_singleton) fC)]
    with r hs hv hp
  have vert : ∀ y, Glued d x y → ∀ v, d.vertex v ∈ ball y r → d.vertex v = y := fun y g v h => by
    by_contra n
    exact (hv y g v (fun e => n (mem_singleton_iff.mp e).symm) _ rfl).not_gt h
  have sides : ∀ y, Glued d x y → ∀ i t, d.side i t ∈ ball y r → ∃ s, y = d.side i s := fun y g i t h => by
    by_contra n
    exact (hs y g i (fun ⟨s,e⟩ => n ⟨s,e.symm⟩) _ ⟨t,rfl⟩).not_gt h
  have sat : assembled d ⁻¹' (assembled d '' patches d x r) = patches d x r := by
    refine Subset.antisymm (fun p ⟨p',hp',e⟩ => ?_) (subset_preimage_image _ _)
    refine (glued_closed (S := patches d x r) ?_ (assembled_iff.mp e)).mp hp'
    have one {a b : P} (k : identifications d a b) (ha : a ∈ patches d x r) : b ∈ patches d x r := by
      obtain ⟨y,g,hy⟩ := mem_iUnion₂.mp ha
      rcases k with ⟨i,j,t,m,rfl,rfl⟩ | ⟨v,w,m,rfl,rfl⟩
      · obtain ⟨s,rfl⟩ := sides y g i t hy
        refine mem_iUnion₂.mpr ⟨d.side j s,g.trans _ _ _ (.rel _ _ (.inl ⟨i,j,s,m,rfl,rfl⟩)),?_⟩
        rw [mem_ball,← hd.even i j t s m]; exact hy
      · obtain rfl := vert y g v hy
        exact mem_iUnion₂.mpr ⟨d.vertex w,g.trans _ _ _ (.rel _ _ (.inr ⟨v,w,m,rfl,rfl⟩)),
          mem_ball_self (pos_of_mem_ball hy)⟩
    have back {a b : P} (k : identifications d a b) : identifications d b a := by
      rcases k with ⟨i,j,t,m,ha,hb⟩ | ⟨v,w,m,ha,hb⟩
      · exact .inl ⟨j,i,t,d.matchEdges.symm m,hb,ha⟩
      · exact .inr ⟨w,v,d.matchVertices.symm m,hb,ha⟩
    exact fun a b k => ⟨one k,one (back k)⟩
  refine ⟨?_,sat,fun y y' g g' n => ?_,vert,sides⟩
  · refine isQuotientMap_quotient_mk'.isOpen_preimage.mp ?_
    change IsOpen (assembled d ⁻¹' (assembled d '' patches d x r))
    rw [sat]
    exact isOpen_biUnion fun _ _ => isOpen_ball
  · have := hp y g ⟨y',g'⟩ n y' rfl
    exact ball_disjoint_ball (by rw [dist_comm]; linarith)

end
end Kinsey.TopologyOfSurfaces.Chapter04
