import Kinsey.TopologyOfSurfaces.Chapter05.TwistBound
import Kinsey.TopologyOfSurfaces.Chapter05.ProjectiveCountries
import Kinsey.TopologyOfSurfaces.Chapter07.Geometry

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter07 TwistBound Function
noncomputable section

namespace ProjectiveSigns

private def turn (b : Bit) (x : Sky) := if b = 0 then x else anti x

private lemma bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

private lemma turn_add (a b : Bit) (x : Sky) : turn b (turn a x) = turn (a+b) x := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    simp [turn,twice,anti_twice]

private lemma turn_cont (b : Bit) : Continuous (turn b) := by
  unfold turn
  by_cases h : b = 0
  · simp only [if_pos h]; exact continuous_id
  · simp only [if_neg h]; exact anti_cont

private lemma turn_lines (b : Bit) (x : Sky) : lines (turn b x) = lines x := by
  unfold turn
  split
  · rfl
  · exact (figure_7_20.2.2 _ _).mpr (.inr rfl)

private lemma distinguish (x : Sky) : Injective (fun b => turn b x) := by
  intro a b eq
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    simp [turn,show anti x ≠ x from Chapter01.opposite_ne x,
      show x ≠ anti x from (Chapter01.opposite_ne x).symm] at *

private lemma relative {x y : Sky} (h : lines x = lines y) : ∃ b, x = turn b y := by
  rcases (figure_7_20.2.2 x y).mp h with e|e
  · exact ⟨0,by simpa [turn] using e⟩
  · exact ⟨1,by simpa [turn] using e⟩

variable {I V : Type*} [DecidableEq V] (T : Triangulation I V ProjectivePlane)

private lemma liftFace (i : I) :
    ∃ f : C(Face (T.labels i),Sky), ∀ p, lines (f p) = T.chart i p := by
  have convex := convex_stdSimplex ℝ ↥(T.labels i)
  letI : ContractibleSpace (Face (T.labels i)) :=
    convex.contractibleSpace ⟨_,(bary T i).property⟩
  letI : LocallyPathConnectedSpace (Face (T.labels i)) := convex.locallyPathConnectedSpace
  obtain ⟨x,hx⟩ := figure_7_20.2.1 (T.chart i (bary T i))
  obtain ⟨f,⟨_,hf⟩,_⟩ := example_7_17_cover.1.existsUnique_continuousMap_lifts
    ⟨T.chart i,T.continuous i⟩ (bary T i) x hx
  exact ⟨f,fun p => congrFun hf p⟩

private def segment {s : Finset V} (p q : Face s) (t : unitInterval) : Face s :=
  ⟨(1-t.val) • p.val + t.val • q.val,
    convex_stdSimplex ℝ ↥s p.property q.property (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _)⟩

private lemma segment_cont {s : Finset V} (p q : Face s) : Continuous (segment p q) :=
  (show Continuous fun t : unitInterval => (1-t.val) • p.val + t.val • q.val by fun_prop).subtype_mk _

private lemma segment_weight {s : Finset V} (p q : Face s) (t : unitInterval) (v : V) :
    weight (segment p q t) v = (1-t.val) * weight p v + t.val * weight q v := by
  by_cases hv : v ∈ s <;> simp [segment,weight,hv]

-- A common subface is convex in barycentric coordinates. Agreement
-- at one point propagates along every straight segment in that subface.
private lemma compare {i j : I} (f : Face (T.labels i) → Sky) (g : Face (T.labels j) → Sky)
    (hf : Continuous f) (hg : Continuous g)
    (pf : ∀ p, lines (f p) = T.chart i p) (pg : ∀ q, lines (g q) = T.chart j q)
    {p u : Face (T.labels i)} {q v : Face (T.labels j)}
    (start : f p = g q) (stop : T.chart i u = T.chart j v) : f u = g v := by
  have a := (T.fibers i j p q).mp (by rw [← pf,← pg,start])
  have b := (T.fibers i j u v).mp stop
  have same : lines ∘ (f ∘ segment p u) = lines ∘ (g ∘ segment q v) := by
    funext t
    simp only [comp_apply,pf,pg,T.fibers]
    funext w
    rw [segment_weight,segment_weight,a,b]
  have first {s : Finset V} (x y : Face s) : segment x y 0 = x :=
    Subtype.ext (by simp [segment])
  have last {s : Finset V} (x y : Face s) : segment x y 1 = y :=
    Subtype.ext (by simp [segment])
  have eq := example_7_17_cover.1.eq_of_comp_eq (hf.comp (segment_cont p u))
    (hg.comp (segment_cont q v)) same 0 (by simp only [comp_apply,first,start])
  simpa only [comp_apply,last] using congrFun eq 1

private lemma noSection (f : ∀ i, Face (T.labels i) → Sky)
    (hc : ∀ i, Continuous (f i)) (lifted : ∀ i p, lines (f i p) = T.chart i p)
    (agree : ∀ i j p q, T.chart i p = T.chart j q → f i p = f j q) : False := by
  have cover (x : ProjectivePlane) : ∃ i p, T.chart i p = x :=
    Set.iUnion_eq_univ_iff.mp T.cover x
  choose i p hp using cover
  let s := fun x => f (i x) (p x)
  have chart (j) : s ∘ T.chart j = f j :=
    funext fun q => agree _ _ _ _ (hp (T.chart j q))
  have cont : Continuous s := by
    apply continuous_iff_isClosed.mpr
    intro U hU
    apply T.finalTopology
    intro j
    rw [← Set.preimage_comp,chart]
    exact hU.preimage (hc j)
  have right (x) : lines (s x) = x := (lifted _ _).trans (hp x)
  obtain ⟨c,hc',_,loop,noLift⟩ := p172_l22
  exact noLift (s ∘ lines ∘ c) (cont.comp (figure_7_20.1.comp hc'))
    (funext fun t => right (lines (c t))) (congrArg s loop)

theorem twisted : Twisted T.labels := by
  classical
  choose f hf using liftFace T
  have point (i) (v : V) : ∃ p : Face (T.labels i),
      v ∈ T.labels i → ∀ w, weight p w = if w = v then 1 else 0 := by
    by_cases h : v ∈ T.labels i
    · obtain ⟨p,hp⟩ := Face.corner (s := T.labels i) ⟨v,h⟩
      exact ⟨p,fun _ => hp⟩
    · exact ⟨bary T i,fun hv => (h hv).elim⟩
  choose corner hc using point
  let atVertex := fun i v => T.chart i (corner i v)
  have common (i j v) (hi : v ∈ T.labels i) (hj : v ∈ T.labels j) :
      atVertex i v = atVertex j v :=
    (T.fibers _ _ _ _).mpr (funext fun w => (hc i v hi w).trans (hc j v hj w).symm)
  choose reference href using (show ∀ y, ∃ x, lines x = y from figure_7_20.2.1)
  have orient (i v) : ∃ b, f i (corner i v) = turn b (reference (atVertex i v)) :=
    relative ((hf i (corner i v)).trans (href (atVertex i v)).symm)
  choose s hs using orient
  refine ⟨s,?_,?_⟩
  · intro i j
    by_cases h : ∃ a, a ∈ T.labels i ∧ a ∈ T.labels j
    · obtain ⟨a,hi,hj⟩ := h
      obtain ⟨d,hd⟩ := relative ((hf i (corner i a)).trans
        ((common i j a hi hj).trans (hf j (corner j a)).symm))
      refine ⟨d,fun v hvi hvj => ?_⟩
      have eq := compare T (i := i) (j := j) (f i) (turn d ∘ f j) (f i).continuous
        ((turn_cont d).comp (f j).continuous) (hf i)
        (fun q => (turn_lines d _).trans (hf j q)) (p := corner i a) (q := corner j a)
        (u := corner i v) (v := corner j v) hd (common i j v hvi hvj)
      simp only [comp_apply,hs,common i j v hvi hvj,turn_add] at eq
      exact distinguish _ eq
    · exact ⟨0,fun v hi hj => (h ⟨v,hi,hj⟩).elim⟩
  · rintro ⟨x,hx⟩
    choose d hd using hx
    let g := fun i => turn (d i) ∘ f i
    have cont (i) : Continuous (g i) := (turn_cont _).comp (f i).continuous
    have lift (i p) : lines (g i p) = T.chart i p := (turn_lines _ _).trans (hf i p)
    have val (i v) (hv : v ∈ T.labels i) :
        g i (corner i v) = turn (x v) (reference (atVertex i v)) := by
      unfold g
      rw [comp_apply,hs,turn_add,hd i v hv,add_assoc,twice,add_zero]
    apply noSection T g cont lift
    intro i j p q eq
    obtain ⟨v,hi,hj⟩ := (tile_inter T i j).mp ⟨_,⟨p,rfl⟩,⟨q,eq.symm⟩⟩
    exact compare T (i := i) (j := j) (g i) (g j) (cont i) (cont j) (lift i) (lift j)
      (p := corner i v) (q := corner j v) (by rw [val i v hi,val j v hj,common i j v hi hj]) eq

end ProjectiveSigns

theorem exercise_5_15_2_projective :
    (∀ {I V : Type*} [Fintype I] [DecidableEq V] (T : Triangulation I V ProjectivePlane),
      TriangulatedSurface T →
        6 ≤ (used T.labels).card ∧ 15 ≤ (sides T.labels).card ∧ 10 ≤ Fintype.card I) ∧
    (∃ T : Triangulation (Fin 10) (Fin 6) ProjectivePlane, TriangulatedSurface T ∧
      census T.labels = ⟨6,15,10⟩) := by
  obtain ⟨S,_,hS,counts⟩ := projectiveCensus
  refine ⟨?_,S,hS,counts⟩
  intro I V fi dv T h
  obtain ⟨i,_⟩ := Set.iUnion_eq_univ_iff.mp T.cover (center S 0)
  letI : Nonempty I := ⟨i⟩
  have connected : PreconnectedSpace ProjectivePlane := by
    letI : PreconnectedSpace Chapter01.Disc :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    have surj : Surjective project := by
      rintro ⟨_,z,rfl⟩
      exact ⟨z,rfl⟩
    constructor
    rw [← Set.range_eq_univ.mpr surj]
    exact isPreconnected_range project_cont
  have bound := TwistBound.count T connected h (ProjectiveSigns.twisted T) i
  have inc := count_incidence T.labels h
  have lower := four_vertices T.labels h
  have upper := simple_bound T.labels
  have sizes : (used T.labels).card = 4 ∨ (used T.labels).card = 5 ∨
      6 ≤ (used T.labels).card := by omega
  rcases sizes with he|he|he
  · rw [he] at upper; norm_num [Nat.choose_two_right] at upper; omega
  · rw [he] at upper; norm_num [Nat.choose_two_right] at upper; omega
  · omega
abbrev SharpProjectiveTriangulationCounts := exercise_5_15_2_projective

theorem exercise_5_15_3_projective :
    ∃ T : Triangulation (Fin 10) (Fin 6) ProjectivePlane, T.labels = mesh₃ ∧
      TriangulatedSurface T ∧ census T.labels = ⟨6,15,10⟩ ∧
      ∀ {I V : Type*} [Fintype I] [DecidableEq V] (U : Triangulation I V ProjectivePlane),
        TriangulatedSurface U →
          6 ≤ (used U.labels).card ∧ 15 ≤ (sides U.labels).card ∧ 10 ≤ Fintype.card I := by
  obtain ⟨T,he,h,counts⟩ := projectiveCensus
  exact ⟨T,he,h,counts,exercise_5_15_2_projective.1⟩
abbrev MinimalSixVertexProjectiveMesh := exercise_5_15_3_projective

end
end Kinsey.TopologyOfSurfaces.Chapter05
