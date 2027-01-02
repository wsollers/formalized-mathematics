import Kinsey.TopologyOfSurfaces.Chapter04.FlatPieces

/-!
Figures 4.10 and 4.11 (pages 60 and 61): in a complex built from convex polygons and loose
segments, an inner point of an edge has a neighborhood made of half-discs glued along their
diameters, and a vertex has one made of sectors and half-open intervals.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Flats
open Set Metric Topology Filter Function
noncomputable section

local notation "I" => unitInterval

/-- A convex polygon or a loose segment. -/
inductive Shape where
  | polygon (P : Polygon)
  | stick (l : ℝ) (pos : 0 < l)

namespace Shape

def region : Shape → Set ℂ
  | polygon P => P.region
  | stick l _ => {z | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ l}

abbrev Side : Shape → Type
  | polygon P => ZMod P.n
  | stick _ _ => Unit

/-- The corners; `false` and `true` are the left and right ends of a loose segment. -/
abbrev Corner : Shape → Type
  | polygon P => ZMod P.n
  | stick _ _ => Bool

def spot : (S : Shape) → S.Corner → ℂ
  | polygon P => P.corner
  | stick l _ => fun b => if b then (l : ℂ) else 0

def tail : (S : Shape) → S.Side → S.Corner
  | polygon _ => fun k => k
  | stick _ _ => fun _ => false

def head : (S : Shape) → S.Side → S.Corner
  | polygon P => fun k => (k+1 : ZMod P.n)
  | stick _ _ => fun _ => true

def length (S : Shape) (a : S.Side) : ℝ := ‖S.spot (S.head a)-S.spot (S.tail a)‖

def line (S : Shape) (a : S.Side) (s : ℝ) : ℂ := S.spot (S.tail a)+s*(S.spot (S.head a)-S.spot (S.tail a))

/-- The directions leading from an inner point of a side into the piece: a half-plane for a
polygon, and the line itself for a loose segment. -/
def alongside : (S : Shape) → S.Side → Set ℂ
  | polygon P => fun k => {w | 0 ≤ cross (P.corner (k+1)-P.corner k) w}
  | stick _ _ => fun _ => {w | w.im = 0}

/-- The directions leading from a corner into the piece: the wedge between its two sides for a
polygon, and a half-line for a loose segment. -/
def wedge : (S : Shape) → S.Corner → Set ℂ
  | polygon P => fun k => {w | 0 ≤ cross (P.corner k-P.corner (k-1)) w ∧ 0 ≤ cross (P.corner (k+1)-P.corner k) w}
  | stick _ _ => fun b => if b then {w | w.im = 0 ∧ w.re ≤ 0} else {w | w.im = 0 ∧ 0 ≤ w.re}

instance (S : Shape) : Finite S.Side := by
  cases S with
  | polygon P => haveI : NeZero P.n := ⟨by have := P.three; omega⟩; exact inferInstanceAs (Finite (ZMod P.n))
  | stick => exact inferInstanceAs (Finite Unit)

instance (S : Shape) : Finite S.Corner := by
  cases S with
  | polygon P => haveI : NeZero P.n := ⟨by have := P.three; omega⟩; exact inferInstanceAs (Finite (ZMod P.n))
  | stick => exact inferInstanceAs (Finite Bool)

theorem compact (S : Shape) : IsCompact S.region := by
  cases S with
  | polygon P => exact P.compact
  | stick l h =>
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨l,?_⟩)
    · exact (isClosed_eq Complex.continuous_im continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const))
    · rintro z ⟨a,b,c⟩
      rw [mem_closedBall,dist_zero_right,show z = (z.re : ℂ) from Complex.ext rfl (by simp [a]),Complex.norm_real,
        Real.norm_of_nonneg b]
      exact c

lemma spot_mem (S : Shape) (c : S.Corner) : S.spot c ∈ S.region := by
  cases S with
  | polygon P => exact fun k => P.height_nonneg k c
  | stick l h => cases c <;> simp [spot,region,h.le]

lemma line_mem (S : Shape) (a : S.Side) (s : I) : S.line a s ∈ S.region := by
  cases S with
  | polygon P => exact ((P.side_points a).ge ⟨s,rfl⟩).1
  | stick l h =>
    have := s.2.1; have := s.2.2
    simp [line,spot,head,tail,region]
    exact ⟨by positivity,by nlinarith⟩

lemma length_pos (S : Shape) (a : S.Side) : 0 < S.length a := by
  cases S with
  | polygon P => exact norm_pos_iff.mpr (sub_ne_zero.mpr (P.corner_ne a))
  | stick l h => simp [length,spot,head,tail,h.ne']

lemma line_dist (S : Shape) (a : S.Side) (s t : ℝ) : dist (S.line a s) (S.line a t) = |s-t| * S.length a := by
  rw [dist_eq_norm,length,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  congr 1; simp only [line]; push_cast; ring

lemma line_inj (S : Shape) (a : S.Side) : Injective (S.line a) := fun s t h => by
  have := S.line_dist a s t
  rw [h,dist_self] at this
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_right (S.length_pos a).ne'))

lemma line_spot (S : Shape) {a : S.Side} {c : S.Corner} {s : I} (h : S.line a s = S.spot c) : s = 0 ∨ s = 1 := by
  by_contra n
  push Not at n
  have h0 : (0:ℝ) < s := unitInterval.pos_iff_ne_zero.mpr n.1
  have h1 : (s:ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr n.2
  cases S with
  | polygon P =>
    have q (j : ZMod P.n) (e : P.height j (P.corner c) = 0) : j = a := by
      have i := P.height_inner (k := a) (j := j) h0 h1
      change P.corner a+s*(P.corner (a+1)-P.corner a) = P.corner c at h
      rw [h] at i
      exact i.elim And.right fun p => absurd e p.ne'
    have q1 := q c (by simp [Polygon.height,cross])
    have q2 := q (c-1) (by unfold Polygon.height cross; rw [sub_add_cancel]; ring)
    exact P.one_ne (by linear_combination q1-q2)
  | stick l k =>
    cases c <;> simp only [line,spot,head,tail,if_true,if_false,Bool.false_eq_true,zero_add,sub_zero] at h
    · rcases mul_eq_zero.mp (show (s:ℝ)*l = 0 by exact_mod_cast h) with h | h
      · exact h0.ne' h
      · exact k.ne' h
    · exact h1.ne (mul_right_cancel₀ k.ne' (show (s:ℝ)*l = 1*l by rw [one_mul]; exact_mod_cast h))

lemma line_meet (S : Shape) {a b : S.Side} {s t : I} (h : S.line a s = S.line b t) :
    (a = b ∧ s = t) ∨ s = 0 ∨ s = 1 := by
  by_cases n : s = 0 ∨ s = 1
  · exact .inr n
  push Not at n
  have h0 : (0:ℝ) < s := unitInterval.pos_iff_ne_zero.mpr n.1
  have h1 : (s:ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr n.2
  have ab : a = b := by
    cases S with
    | polygon P =>
      have i := P.height_inner (k := a) (j := b) h0 h1
      have z := ((P.side_points b).ge ⟨t,rfl⟩).2
      change P.corner a+s*(P.corner (a+1)-P.corner a) = P.corner b+t*(P.corner (b+1)-P.corner b) at h
      rw [h] at i
      exact (i.elim And.right fun p => absurd z p.ne').symm
    | stick => rfl
  subst ab
  exact .inl ⟨rfl,Subtype.ext (S.line_inj a h)⟩

/-- Near an inner point of a side the piece is a half-disc, or an interval. -/
lemma near_side (S : Shape) (a : S.Side) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∀ᶠ z in 𝓝 (S.line a s), z ∈ S.region ↔ z-S.line a s ∈ S.alongside a := by
  cases S with
  | polygon P =>
    haveI : NeZero P.n := ⟨by have := P.three; omega⟩
    have far : ∀ᶠ z in 𝓝 (line (polygon P) a s), ∀ j : ZMod P.n, j ≠ a → 0 < P.height j z := by
      refine eventually_all.mpr fun j => ?_
      by_cases e : j = a
      · exact .of_forall fun _ n => absurd e n
      have p := (P.height_inner (k := a) (j := j) h0 h1).resolve_left fun q => e q.2
      filter_upwards [(cross_cont _ _).continuousAt.eventually (lt_mem_nhds p)] with z hz _ using hz
    filter_upwards [far] with z hz
    have e : P.height a z = cross (P.corner (a+1)-P.corner a) (z-line (polygon P) a s) := by
      rw [P.height_shift a (line (polygon P) a s)]
      have : P.height a (line (polygon P) a s) = 0 := by
        simp [line,spot,head,tail,Polygon.height,cross]; ring
      rw [this,zero_add]
    change (∀ j, 0 ≤ P.height j z) ↔ 0 ≤ cross (P.corner (a+1)-P.corner a) _
    rw [← e]
    refine ⟨fun h => h a,fun h j => ?_⟩
    by_cases k : j = a
    · subst k; exact h
    · exact (hz j k).le
  | stick l h =>
    have e : line (stick l h) a s = ((s*l : ℝ) : ℂ) := by simp [line,spot,head,tail]
    rw [e]
    have re := Complex.continuous_re.continuousAt (x := ((s*l : ℝ) : ℂ))
    filter_upwards [re.eventually (lt_mem_nhds (a := 0) (by rw [Complex.ofReal_re]; positivity)),
      re.eventually (gt_mem_nhds (a := l) (by rw [Complex.ofReal_re]; nlinarith))] with z a b
    simp only [region,alongside,mem_setOf_eq,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact ⟨And.left,fun q => ⟨q,a.le,b.le⟩⟩

/-- Near a corner the piece is a sector, or a half-open interval. -/
lemma near_spot (S : Shape) (c : S.Corner) :
    ∀ᶠ z in 𝓝 (S.spot c), z ∈ S.region ↔ z-S.spot c ∈ S.wedge c := by
  cases S with
  | polygon P =>
    haveI : NeZero P.n := ⟨by have := P.three; omega⟩
    change ZMod P.n at c
    have far : ∀ᶠ z in 𝓝 (P.corner c), ∀ j : ZMod P.n, j ≠ c → j ≠ c-1 → 0 < P.height j z := by
      refine eventually_all.mpr fun j => ?_
      by_cases e : j = c
      · exact .of_forall fun _ n => absurd e n
      by_cases e' : j = c-1
      · exact .of_forall fun _ _ n => absurd e' n
      have p := (P.height_corner j c).resolve_left fun q => q.2.elim (fun k => e k.symm) fun k => e' (by rw [k]; ring)
      filter_upwards [(cross_cont _ _).continuousAt.eventually (lt_mem_nhds p)] with z hz _ _ using hz
    change ∀ᶠ z in 𝓝 (P.corner c), _
    filter_upwards [far] with z hz
    have e : P.height c z = cross (P.corner (c+1)-P.corner c) (z-P.corner c) := rfl
    have e' : P.height (c-1) z = cross (P.corner c-P.corner (c-1)) (z-P.corner c) := by
      unfold Polygon.height cross; rw [sub_add_cancel]; simp; ring
    change (∀ j, 0 ≤ P.height j z) ↔ 0 ≤ cross (P.corner c-P.corner (c-1)) (z-P.corner c) ∧
      0 ≤ cross (P.corner (c+1)-P.corner c) (z-P.corner c)
    rw [← e,← e']
    refine ⟨fun h => ⟨h _,h _⟩,fun h j => ?_⟩
    by_cases k : j = c
    · subst k; exact h.2
    by_cases k' : j = c-1
    · subst k'; exact h.1
    exact (hz j k k').le
  | stick l h =>
    cases c with
    | false =>
      change ∀ᶠ z in 𝓝 (0:ℂ), _
      filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (a := l) (by simpa using h))] with z a
      have : spot (stick l h) false = 0 := rfl
      simp only [this,region,wedge,mem_setOf_eq,sub_zero]
      exact ⟨fun q => ⟨q.1,q.2.1⟩,fun q => ⟨q.1,q.2,a.le⟩⟩
    | true =>
      change ∀ᶠ z in 𝓝 (l:ℂ), _
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (a := 0) (by simpa using h))] with z a
      have : spot (stick l h) true = (l:ℂ) := rfl
      simp only [this,region,wedge,mem_setOf_eq,Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re,
        sub_zero,sub_nonpos,if_true]
      exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,a.le,q.2⟩⟩

end Shape

variable {ι : Type} {S : ι → Shape}

/-- The pieces laid out side by side. -/
def Pieces (S : ι → Shape) : Type := Σ i, ↥(S i).region

instance : MetricSpace (Pieces S) := Metric.Sigma.metricSpace

/-- The point `y` of piece `i`. -/
def put (i : ι) (y : (S i).region) : Pieces S := ⟨i,y⟩

/-- What the set `U` cuts out of piece `i`, as a plane figure. -/
def outline (i : ι) (U : Set (Pieces S)) : Set ℂ := {z | ∃ h : z ∈ (S i).region, put i ⟨z,h⟩ ∈ U}

def atSide (x : Σ i, (S i).Side) (t : I) : Pieces S := put x.1 ⟨(S x.1).line x.2 t,(S x.1).line_mem x.2 t⟩

def atCorner (x : Σ i, (S i).Corner) : Pieces S := put x.1 ⟨(S x.1).spot x.2,(S x.1).spot_mem x.2⟩

lemma pieces_dist {i : ι} (x y : (S i).region) : dist (put i x) (put i y) = dist x.val y.val :=
  Metric.Sigma.dist_same (E := fun i => ↥(S i).region) i x y

lemma ball_outline {i : ι} (y : (S i).region) {r : ℝ} (r1 : r ≤ 1) :
    (ball (put i y) r = put i '' ball y r) ∧
    outline i (ball (put i y) r) = {z ∈ (S i).region | dist z y.val < r} := by
  constructor
  · ext ⟨j,z⟩
    constructor
    · intro h
      obtain rfl : j = i := Metric.Sigma.fst_eq_of_dist_lt_one (E := fun i => ↥(S i).region) _ _ ((mem_ball.mp h).trans_le r1)
      exact ⟨z,(pieces_dist z y).symm.trans_lt h,rfl⟩
    · rintro ⟨w,hw,e⟩
      rw [← e]; exact (pieces_dist w y).trans_lt hw
  · ext z
    exact ⟨fun ⟨h,k⟩ => ⟨h,(pieces_dist ⟨z,h⟩ y).symm.trans_lt k⟩,fun ⟨h,k⟩ => ⟨h,(pieces_dist ⟨z,h⟩ y).trans_lt k⟩⟩

/-- Building instructions: finitely many pieces, arrows on the sides, the sides to be glued, and
further corners to be glued. Sides that are glued have equal lengths. -/
structure Kit (ι : Type) where
  shape : ι → Shape
  along : (Σ i, (shape i).Side) → Bool
  sides : Setoid (Σ i, (shape i).Side)
  corners : Setoid (Σ i, (shape i).Corner)
  equal : ∀ a b, sides.r a b → (shape a.1).length a.2 = (shape b.1).length b.2

namespace Kit
variable (K : Kit ι)

/-- Side `a`, run through in the direction of its arrow. -/
def edge (a : Σ i, (K.shape i).Side) (t : I) : Pieces K.shape :=
  atSide a (if K.along a then t else unitInterval.symm t)

lemma edge_dist (a : Σ i, (K.shape i).Side) (s t : I) :
    dist (K.edge a s) (K.edge a t) = |(s:ℝ)-t| * (K.shape a.1).length a.2 := by
  refine (pieces_dist _ _).trans ?_
  rw [Shape.line_dist]
  cases K.along a
  · simp only [Bool.false_eq_true,if_false,unitInterval.coe_symm_eq]
    rw [show 1-(s:ℝ)-(1-t) = -((s:ℝ)-t) by ring,abs_neg]
  · simp

lemma turn_end (b : Bool) {t : I} : ((if b then t else unitInterval.symm t) = 0 ∨
    (if b then t else unitInterval.symm t) = 1) ↔ t = 0 ∨ t = 1 := by
  cases b
  · simp only [Bool.false_eq_true,if_false]
    rw [unitInterval.symm_eq_zero,unitInterval.symm_eq_one,or_comm]
  · simp

lemma edge_end (a : Σ i, (K.shape i).Side) {t : I} (h : t = 0 ∨ t = 1) : ∃ v, K.edge a t = atCorner v := by
  have q : ∀ s : I, s = 0 ∨ s = 1 → ∃ v, atSide (S := K.shape) a s = atCorner v := by
    rintro s (rfl | rfl)
    · exact ⟨⟨a.1,(K.shape a.1).tail a.2⟩,congrArg (put a.1) (Subtype.ext (by simp [Shape.line]))⟩
    · exact ⟨⟨a.1,(K.shape a.1).head a.2⟩,congrArg (put a.1) (Subtype.ext (by simp [Shape.line]))⟩
  exact q _ ((turn_end _).mpr h)

lemma edge_inj (a : Σ i, (K.shape i).Side) : Injective (K.edge a) := fun s t h => by
  have := K.edge_dist a s t
  rw [h,dist_self] at this
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
    ((mul_eq_zero.mp this.symm).resolve_right (Shape.length_pos _ _).ne')))

lemma edge_cont (a : Σ i, (K.shape i).Side) : Continuous (K.edge a) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_,(Shape.length_pos _ a.2).le⟩) fun s t => ?_).continuous
  rw [K.edge_dist]; exact (mul_comm _ _).le

def plan : PlanarInstructions (Pieces K.shape) (Σ i, (K.shape i).Side) (Σ i, (K.shape i).Corner) where
  side := K.edge
  parametrized a := ((K.edge_cont a).isClosedEmbedding (K.edge_inj a)).isEmbedding
  vertex := atCorner
  initial a := K.edge_end a (.inl rfl)
  terminal a := K.edge_end a (.inr rfl)
  matchEdges := K.sides
  matchVertices := K.corners

/-- The complex that is built. -/
abbrev Space := AssembledDiagram K.plan

lemma tidy : Tidy K.plan where
  corner := by
    rintro ⟨i,a⟩ t ⟨j,c⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
    exact (turn_end _).mp (Shape.line_spot _ (congrArg Subtype.val (eq_of_heq h)))
  apart := by
    rintro ⟨i,a⟩ ⟨j,b⟩ s t h
    have h' := h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
    rcases Shape.line_meet _ (congrArg Subtype.val (eq_of_heq h)) with ⟨e,_⟩ | e
    · change a = b at e
      subst e
      exact .inl ⟨rfl,K.edge_inj _ h'⟩
    · exact .inr ((turn_end _).mp e)
  even a b s t h := by
    change dist (K.edge a s) (K.edge a t) = dist (K.edge b s) (K.edge b t)
    rw [edge_dist,edge_dist,K.equal a b h]

end Kit

/-- Figure 4.10: let `y` be an inner point of an edge. For every small radius `r` the points glued
to form `y` have neighborhoods of radius `r` in their pieces which are half-discs (intervals in a
loose segment), do not overlap and contain no corner. They are glued exactly along their diameters,
and together they form an open neighborhood of `y` in the complex. -/
theorem figure_4_10 [Finite ι] (K : Kit ι) (a : Σ i, (K.shape i).Side) {t : I} (ht : t ≠ 0 ∧ t ≠ 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let N := ⋃ b ∈ {b | K.sides.r a b}, ball (K.edge b t) r
      (∀ y, assembled K.plan (K.edge a t) = assembled K.plan y ↔ ∃ b, K.sides.r a b ∧ y = K.edge b t) ∧
      IsOpen (assembled K.plan '' N) ∧ assembled K.plan (K.edge a t) ∈ assembled K.plan '' N ∧
      assembled K.plan ⁻¹' (assembled K.plan '' N) = N ∧
      (∀ b, K.sides.r a b →
        ball (K.edge b t) r ⊆ range (put b.1) ∧
        outline b.1 (ball (K.edge b t) r) = {z | dist z (K.edge b t).2.val < r ∧
          z-(K.edge b t).2.val ∈ (K.shape b.1).alongside b.2}) ∧
      (∀ b c, K.sides.r a b → K.sides.r a c → b ≠ c → Disjoint (ball (K.edge b t) r) (ball (K.edge c t) r)) ∧
      (∀ v, atCorner v ∉ N) ∧
      ∀ b c, K.sides.r a b → K.sides.r a c → ∀ p ∈ ball (K.edge b t) r, ∀ q ∈ ball (K.edge c t) r,
        (assembled K.plan p = assembled K.plan q ↔ p = q ∨ ∃ s, p = K.edge b s ∧ q = K.edge c s) := by
  have hd := K.tidy
  have hn : ¬ (t = 0 ∨ t = 1) := by tauto
  have gl (y) : Glued K.plan (K.edge a t) y ↔ ∃ b, K.sides.r a b ∧ y = K.edge b t := glued_side hd hn
  have shapes : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b : Σ i, (K.shape i).Side, ∀ z, dist z (K.edge b t).2.val < r →
      (z ∈ (K.shape b.1).region ↔ z-(K.edge b t).2.val ∈ (K.shape b.1).alongside b.2) := by
    refine eventually_all.mpr fun b => ?_
    have n := (not_congr (Kit.turn_end (K.along b))).mpr hn
    push Not at n
    obtain ⟨ε,e0,h⟩ := Metric.eventually_nhds_iff.mp ((K.shape b.1).near_side b.2
      (unitInterval.pos_iff_ne_zero.mpr n.1) (unitInterval.lt_one_iff_ne_one.mpr n.2))
    filter_upwards [Ioc_mem_nhdsGT e0] with r hr z hz
    exact h (hz.trans_le hr.2)
  filter_upwards [common_radius hd (K.edge a t),shapes,Ioc_mem_nhdsGT one_pos,self_mem_nhdsWithin]
    with r ⟨op,sat,dis,vert,sides⟩ sh r1 r0
  have eN : patches K.plan (K.edge a t) r = ⋃ b ∈ {b | K.sides.r a b}, ball (K.edge b t) r := by
    ext p
    simp only [patches,mem_iUnion₂,mem_setOf_eq,exists_prop]
    exact ⟨fun ⟨y,g,hp⟩ => by obtain ⟨b,hb,rfl⟩ := (gl y).mp g; exact ⟨b,hb,hp⟩,
      fun ⟨b,hb,hp⟩ => ⟨_,(gl _).mpr ⟨b,hb,rfl⟩,hp⟩⟩
  rw [eN] at op sat
  have vis {b c : Σ i, (K.shape i).Side} (hb : K.sides.r a b) {s} (h : K.edge c s ∈ ball (K.edge b t) r) :
      c = b := by
    obtain ⟨s',e⟩ := sides _ ((gl _).mpr ⟨b,hb,rfl⟩) c s h
    exact ((hd.apart b c t s' e).resolve_right hn).1.symm
  have nov (b) (hb : K.sides.r a b) (v) : atCorner v ∉ ball (K.edge b t) r := fun h => by
    exact hn (hd.corner b t v (vert _ ((gl _).mpr ⟨b,hb,rfl⟩) v h).symm)
  refine ⟨fun y => assembled_iff.trans (gl y),op,?_,sat,fun b hb => ⟨?_,?_⟩,fun b c hb hc n => ?_,?_,?_⟩
  · exact ⟨_,mem_iUnion₂.mpr ⟨a,K.sides.refl a,mem_ball_self r0⟩,rfl⟩
  · exact (ball_outline _ r1.2).1.le.trans (image_subset_range _ _)
  · refine (ball_outline _ r1.2).2.trans ?_
    ext z; exact ⟨fun h => ⟨h.2,(sh b z h.2).mp h.1⟩,fun h => ⟨(sh b z h.1).mpr h.2,h.1⟩⟩
  · exact dis _ _ ((gl _).mpr ⟨b,hb,rfl⟩) ((gl _).mpr ⟨c,hc,rfl⟩) fun e =>
      n ((hd.apart b c t t e).resolve_right hn).1
  · intro v h
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp h
    exact nov b hb v h
  · intro b c hb hc p hp q hq
    rw [assembled_iff]
    refine ⟨fun g => ?_,?_⟩
    · by_cases k : ∃ d s, p = K.edge d s
      · obtain ⟨d,s,rfl⟩ := k
        obtain rfl := vis hb hp
        have hs : ¬ (s = 0 ∨ s = 1) := fun e => by
          obtain ⟨v,hv⟩ := K.edge_end d e
          exact nov d hb v (hv ▸ hp)
        obtain ⟨e,_,rfl⟩ := (glued_side hd hs).mp g
        obtain rfl := vis hc hq
        exact .inr ⟨s,rfl,rfl⟩
      · push Not at k
        exact .inl (glued_face k (fun ⟨v,e⟩ => nov b hb v (by rw [show atCorner v = p from e]; exact hp)) g).symm
    · rintro (rfl | ⟨s,rfl,rfl⟩)
      · exact .refl _
      · exact .rel _ _ (.inl ⟨b,c,s,K.sides.trans (K.sides.symm hb) hc,rfl,rfl⟩)
abbrev HalfDiscsGluedAlongDiameters := @figure_4_10

/-- Figure 4.11: let `B` be a vertex. For every small radius `r` the corners glued to form `B` have
neighborhoods of radius `r` in their pieces which are sectors (half-open intervals in a loose
segment), do not overlap and contain no other corner. They are glued exactly at their tips and
along matched sides, and together they form an open neighborhood of `B` in the complex. -/
theorem figure_4_11 [Finite ι] (K : Kit ι) (v : Σ i, (K.shape i).Corner) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let B := {w | assembled K.plan (atCorner w) = assembled K.plan (atCorner v)}
      let N : Set (Pieces K.shape) := ⋃ w ∈ B, ball (atCorner w) r
      (∀ y, assembled K.plan y = assembled K.plan (atCorner v) ↔ ∃ w ∈ B, y = atCorner w) ∧
      IsOpen (assembled K.plan '' N) ∧ assembled K.plan (atCorner v) ∈ assembled K.plan '' N ∧
      assembled K.plan ⁻¹' (assembled K.plan '' N) = N ∧
      (∀ w ∈ B, ball (atCorner (S := K.shape) w) r ⊆ range (put w.1) ∧
        outline w.1 (ball (atCorner (S := K.shape) w) r) =
          {z | dist z ((K.shape w.1).spot w.2) < r ∧ z-(K.shape w.1).spot w.2 ∈ (K.shape w.1).wedge w.2}) ∧
      (∀ w ∈ B, ∀ w' ∈ B, (atCorner w : Pieces K.shape) ≠ atCorner w' →
        Disjoint (ball (atCorner (S := K.shape) w) r) (ball (atCorner w') r)) ∧
      (∀ w ∈ B, ∀ u, atCorner u ∈ ball (atCorner (S := K.shape) w) r → (atCorner u : Pieces K.shape) = atCorner w) ∧
      ∀ p ∈ N, ∀ q ∈ N, (assembled K.plan p = assembled K.plan q ↔
        p = q ∨ (∃ w ∈ B, ∃ w' ∈ B, p = atCorner w ∧ q = atCorner w') ∨
        ∃ a b s, K.sides.r a b ∧ p = K.edge a s ∧ q = K.edge b s) := by
  have hd := K.tidy
  have gl (y) : Glued K.plan (atCorner v) y ↔
      ∃ w ∈ {w | assembled K.plan (atCorner w) = assembled K.plan (atCorner v)}, y = atCorner w := by
    refine ⟨fun g => ?_,fun ⟨w,hw,e⟩ => e ▸ assembled_iff.mp hw.symm⟩
    obtain ⟨w,rfl⟩ := (glued_vertex hd g).mp ⟨v,rfl⟩
    exact ⟨w,(assembled_iff.mpr g).symm,rfl⟩
  have shapes : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : Σ i, (K.shape i).Corner, ∀ z, dist z ((K.shape w.1).spot w.2) < r →
      (z ∈ (K.shape w.1).region ↔ z-(K.shape w.1).spot w.2 ∈ (K.shape w.1).wedge w.2) := by
    refine eventually_all.mpr fun w => ?_
    obtain ⟨ε,e0,h⟩ := Metric.eventually_nhds_iff.mp ((K.shape w.1).near_spot w.2)
    filter_upwards [Ioc_mem_nhdsGT e0] with r hr z hz
    exact h (hz.trans_le hr.2)
  filter_upwards [common_radius hd (atCorner v),shapes,Ioc_mem_nhdsGT one_pos,self_mem_nhdsWithin]
    with r ⟨op,sat,dis,vert,_⟩ sh r1 r0
  intro B N
  have eN : patches K.plan (atCorner v) r = N := by
    ext p
    simp only [patches,N,mem_iUnion₂,mem_setOf_eq,exists_prop]
    exact ⟨fun ⟨y,g,hp⟩ => by obtain ⟨b,hb,rfl⟩ := (gl y).mp g; exact ⟨b,hb,hp⟩,
      fun ⟨b,hb,hp⟩ => ⟨_,(gl _).mpr ⟨b,hb,rfl⟩,hp⟩⟩
  rw [eN] at op sat
  refine ⟨fun y => ⟨fun h => (gl y).mp (assembled_iff.mp h.symm),fun h => (assembled_iff.mpr ((gl y).mpr h)).symm⟩,
    op,⟨_,mem_iUnion₂.mpr ⟨v,rfl,mem_ball_self r0⟩,rfl⟩,sat,fun w hw => ⟨?_,?_⟩,fun w hw w' hw' n => ?_,
    fun w hw u h => vert _ ((gl _).mpr ⟨w,hw,rfl⟩) u h,?_⟩
  · exact (ball_outline _ r1.2).1.le.trans (image_subset_range _ _)
  · refine (ball_outline _ r1.2).2.trans ?_
    ext z; exact ⟨fun h => ⟨h.2,(sh w z h.2).mp h.1⟩,fun h => ⟨(sh w z h.1).mpr h.2,h.1⟩⟩
  · exact dis _ _ ((gl _).mpr ⟨w,hw,rfl⟩) ((gl _).mpr ⟨w',hw',rfl⟩) n
  · intro p hp q hq
    have tip {p} (hp : p ∈ N) (h : p ∈ range (atCorner (S := K.shape))) : ∃ w ∈ B, p = atCorner w := by
      obtain ⟨u,rfl⟩ := h
      obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp hp
      exact ⟨w,hw,vert _ ((gl _).mpr ⟨w,hw,rfl⟩) u h⟩
    constructor
    · intro g
      rw [assembled_iff] at g
      by_cases h : p ∈ range (atCorner (S := K.shape))
      · obtain ⟨w,hw,e⟩ := tip hp h
        obtain ⟨w',hw',e'⟩ := tip hq ((glued_vertex hd g).mp h)
        exact .inr (.inl ⟨w,hw,w',hw',e,e'⟩)
      by_cases k : ∃ d s, p = K.edge d s
      · obtain ⟨d,s,rfl⟩ := k
        have hs : ¬ (s = 0 ∨ s = 1) := fun e => by
          obtain ⟨v,hv⟩ := K.edge_end d e
          exact h ⟨v,hv.symm⟩
        obtain ⟨e,m,rfl⟩ := (glued_side hd hs).mp g
        exact .inr (.inr ⟨d,e,s,m,rfl,rfl⟩)
      · push Not at k
        exact .inl (glued_face k h g).symm
    · rintro (rfl | ⟨w,hw,w',hw',rfl,rfl⟩ | ⟨a,b,s,m,rfl,rfl⟩)
      · rfl
      · exact hw.trans hw'.symm
      · exact assembled_iff.mpr (.rel _ _ (.inl ⟨a,b,s,m,rfl,rfl⟩))
abbrev SectorsGluedAroundVertex := @figure_4_11

/-- Polygons with any numbers of sides, and loose segments (marked `none`), can be given shapes in
which every side has length one. So equal lengths never restrict which sides may be glued. -/
theorem unit_shapes (n : ι → Option {n : ℕ // 3 ≤ n}) :
    ∃ S : ι → Shape, (∀ i a, (S i).length a = 1) ∧
      ∀ i, match n i, S i with
        | some m, .polygon P => P.n = m
        | none, .stick _ _ => True
        | _, _ => False := by
  have h (i) : ∃ T : Shape, (∀ a, T.length a = 1) ∧
      match n i, T with
        | some m, .polygon P => P.n = m
        | none, .stick _ _ => True
        | _, _ => False := by
    cases n i with
    | none => exact ⟨.stick 1 one_pos,fun _ => by simp [Shape.length,Shape.spot,Shape.head,Shape.tail],trivial⟩
    | some m => obtain ⟨P,e,h⟩ := unit_polygon m.1 m.2; exact ⟨.polygon P,h,e⟩
  choose S h k using h
  exact ⟨S,h,k⟩
abbrev EverySideCanHaveLengthOne := @unit_shapes

end
end Kinsey.TopologyOfSurfaces.Chapter04.Flats
