import Kinsey.TopologyOfSurfaces.Chapter09.Punctures
import Kinsey.TopologyOfSurfaces.Chapter09.GraphTrees
import Kinsey.TopologyOfSurfaces.Chapter04.Homogeneous
import Kinsey.TopologyOfSurfaces.Chapter05.Jumps

/-! The glued rim of a polygon with one corner is a bouquet of circles, one for each pair of
sides, and the punctured surface deforms to it. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09
namespace PuncturedPolygons
open Chapter03 Chapter04 Chapter04.Words Chapter05 Chapter06 Chapter09.GraphMaps Set Function Topology
open Chapter01 (Drawing)
open Chapter01.Drawing.Point (node edge)
open Chapter09.Radial (Without origin)
open Chapter05.Differences (tile_quotient)
open CategoryTheory (Iso)
open scoped ContinuousMap
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- Two rim points agree only if their positions do, once one of them is inside a side. -/
lemma side_apart {N i j : ℕ} (hi : i < N) (hj : j < N) {s t : I} (s0 : 0 < s.val) (s1 : s.val < 1)
    (h : side N i t = side N j s) : i = j ∧ t = s := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have e := rim_inj h
  change Circle.exp (2*Real.pi*((i+t.val)/N)) = Circle.exp (2*Real.pi*((j+s.val)/N)) at e
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp e
  have k : (i:ℝ)+t.val = j+s.val+m*N := by
    have : (i+t.val)/N = (j+s.val)/N+m := by
      have p := Real.two_pi_pos
      apply mul_left_cancel₀ p.ne'
      linear_combination hm
    field_simp at this
    linear_combination this
  obtain ⟨lo,up⟩ := side_bounds hi t
  have jl : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ju : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  have m0 : m = 0 := by
    by_contra hm
    rcases lt_or_gt_of_ne hm with q | q
    · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt q
      nlinarith
    · have : (1:ℝ) ≤ m := by exact_mod_cast q
      nlinarith
  rw [m0] at k
  simp only [Int.cast_zero,zero_mul,add_zero] at k
  have t0 := t.property.1
  have t1 := t.property.2
  have a : i < j+1 := by
    have : (i:ℝ) < (j+1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have b : j < i+1 := by
    have : (j:ℝ) < (i+1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  obtain rfl : i = j := by omega
  exact ⟨rfl,Subtype.ext (by linarith)⟩

lemma side_rim (N i : ℕ) (t : I) : ‖(side N i t).val‖ = 1 := Circle.norm_coe _

instance graph_compact (G : Drawing) : CompactSpace G.Point := by
  refine ⟨?_⟩
  have e : (univ : Set G.Point) = range (node (G := G)) ∪ ⋃ k, range (stroke (G := G) k) := by
    symm
    rw [eq_univ_iff_forall]
    rintro (v | ⟨k,t⟩)
    · exact .inl ⟨v,rfl⟩
    · exact .inr (mem_iUnion.mpr ⟨k,unitInterval.sigmoid t,stroke_inner k t⟩)
  rw [e]
  exact (finite_range _).isCompact.union (isCompact_iUnion fun k => isCompact_range (stroke k).continuous)

variable {w : Word} {L : ℕ} {first second : ℕ → ℕ} {dir : Bool}

/-- Inside the disc nothing is glued. -/
lemma fibers (S : Seams w L first second dir) {x y : D} (h : tile [w] 0 x = tile [w] 0 y) :
    x = y ∨ (‖x.val‖ = 1 ∧ ‖y.val‖ = 1) := by
  classical
  let g : D → Option D := fun z => if ‖z.val‖ = 1 then none else some z
  have e := Differences.respects S g (fun c _ t => by simp only [g,side_rim,if_true]) h
  by_cases hx : ‖x.val‖ = 1 <;> by_cases hy : ‖y.val‖ = 1
  · exact .inr ⟨hx,hy⟩
  all_goals simp only [g,hx,hy,if_true,if_false] at e
  · cases e
  · cases e
  · exact .inl (Option.some.inj e)

/-- Points inside two first sides are glued only if they are equal. -/
lemma apart (S : Seams w L first second dir) {c d : ℕ} (hc : c < L) (hd : d < L) {s t : I}
    (s0 : 0 < s.val) (s1 : s.val < 1)
    (h : tile [w] 0 (side w.length (first d) t) = tile [w] 0 (side w.length (first c) s)) :
    d = c ∧ t = s := by
  let P : D → Prop := fun z => z = side w.length (first c) s ∨
    z = side w.length (second c) (toward dir s)
  have fl {c : ℕ} (hc : c < L) := get_lt (S.at_first c hc)
  have sl {c : ℕ} (hc : c < L) := get_lt (S.at_second c hc)
  have r0 : 0 < (toward dir s).val := by
    cases dir
    · change 0 < 1-s.val; linarith
    · exact s0
  have r1 : (toward dir s).val < 1 := by
    cases dir
    · change 1-s.val < 1; linarith
    · exact s1
  have ti {a b : I} (h : toward dir a = toward dir b) : a = b := by
    rw [← toward_twice dir a,h,toward_twice]
  have on1 {d : ℕ} (hd : d < L) (t : I) :
      P (side w.length (first d) t) ↔ d = c ∧ t = s := by
    constructor
    · rintro (h | h)
      · obtain ⟨a,b⟩ := side_apart (fl hd) (fl hc) s0 s1 h
        have q := S.at_first d hd
        rw [a,S.at_first c hc] at q
        cases q; exact ⟨rfl,b⟩
      · obtain ⟨a,b⟩ := side_apart (fl hd) (sl hc) r0 r1 h
        have q := S.at_first d hd
        rw [a,S.at_second c hc] at q
        cases q; exact ⟨rfl,b⟩
    · rintro ⟨rfl,rfl⟩; exact .inl rfl
  have on2 {d : ℕ} (hd : d < L) (t : I) :
      P (side w.length (second d) (toward dir t)) ↔ d = c ∧ t = s := by
    constructor
    · rintro (h | h)
      · obtain ⟨a,b⟩ := side_apart (sl hd) (fl hc) s0 s1 h
        have q := S.at_second d hd
        rw [a,S.at_first c hc] at q
        cases q; exact ⟨rfl,b⟩
      · obtain ⟨a,b⟩ := side_apart (sl hd) (sl hc) r0 r1 h
        have q := S.at_second d hd
        rw [a,S.at_second c hc] at q
        cases q; exact ⟨rfl,ti b⟩
    · rintro ⟨rfl,rfl⟩; exact .inr rfl
  have e := Differences.respects S P (fun d hd t => propext ((on2 hd t).trans (on1 hd t).symm)) h
  exact (on1 hd t).mp (e.mpr (.inl rfl))

/-- All corners of the polygon are glued to one point. -/
abbrev OneCorner (w : Word) := ∀ k ≤ w.length, corner w k = corner w 0

section Rim
variable (S : Seams w L first second dir) (one : OneCorner w)
include S one

/-- The closed path along a side. -/
def petal (c : Fin L) : Path (corner w 0) (corner w 0) where
  toFun t := tile [w] 0 (side w.length (first c) t)
  continuous_toFun := (tile [w] 0).continuous.comp (side_cont _ _)
  source' := (corner_start w _).trans (one _ (get_lt (S.at_first c c.isLt)).le)
  target' := (corner_stop w _).trans (one _ (get_lt (S.at_first c c.isLt)))

/-- The bouquet laid along the glued rim. -/
def around : C((rose L).Point,Pasted [w]) :=
  draw (G := rose L) (fun _ => corner w 0) (petal S one)

lemma around_edge (c : Fin L) (r : ℝ) : around S one (edge c r) =
    tile [w] 0 (side w.length (first c) (unitInterval.sigmoid r)) := rfl

lemma around_stroke (c : Fin L) (t : I) : around S one (stroke (G := rose L) c t) =
    tile [w] 0 (side w.length (first c) t) :=
  DFunLike.congr_fun (draw_stroke (G := rose L) (fun _ => corner w 0) (petal S one) c) t

lemma around_injective : Injective (around S one) := by
  have inside (c : Fin L) (r : ℝ) : around S one (edge c r) ≠ corner w 0 := fun h => by
    have z : corner w 0 = tile [w] 0 (side w.length (first c) 0) := (petal S one c).source.symm
    rw [around_edge,z] at h
    have := (apart S c.isLt c.isLt (unitInterval.sigmoid_pos r) (unitInterval.sigmoid_lt_one r)
      h.symm).2
    exact (unitInterval.sigmoid_pos r).ne this
  rintro (v | ⟨c,r⟩) (u | ⟨d,q⟩) h
  · exact congrArg node (Subsingleton.elim (α := Fin 1) v u)
  · exact absurd h.symm (inside d q)
  · exact absurd h (inside c r)
  · obtain ⟨a,b⟩ := apart S d.isLt c.isLt (unitInterval.sigmoid_pos q) (unitInterval.sigmoid_lt_one q) h
    obtain rfl := Fin.ext a
    rw [unitInterval.sigmoid_injective b]

lemma around_rim (ne : w ≠ []) (L0 : 0 < L) (z : D) :
    tile [w] 0 z ∈ range (around S one) ↔ ‖z.val‖ = 1 := by
  constructor
  · rintro ⟨v | ⟨c,r⟩,h⟩
    · have z : around S one (node v) = tile [w] 0 (side w.length (first 0) 0) :=
        (petal S one ⟨0,L0⟩).source.symm
      rw [z] at h
      exact (fibers S h).elim (fun e => e ▸ side_rim _ _ _) And.right
    · rw [around_edge] at h
      exact (fibers S h).elim (fun e => e ▸ side_rim _ _ _) And.right
  · intro hz
    have N0 : 0 < w.length := List.length_pos_iff.mpr ne
    obtain ⟨x,x0,x1,hx⟩ := rim_position N0 ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
    have zx : z = post w.length x := hx.symm
    have at_side : ∃ i < w.length, ∃ t : I, z = side w.length i t := by
      rcases x1.eq_or_lt with e | e
      · refine ⟨0,N0,0,?_⟩
        rw [zx,e,post_period N0]; simp [side]
      · refine ⟨⌊x⌋₊,(Nat.floor_lt x0).mpr e,
          ⟨x-⌊x⌋₊,sub_nonneg.mpr (Nat.floor_le x0),by linarith [Nat.lt_floor_add_one x]⟩,?_⟩
        rw [zx,side]; congr 1; ring
    obtain ⟨i,hi,t,rfl⟩ := at_side
    obtain ⟨hc,⟨e,_⟩ | ⟨e,_⟩⟩ := S.only i _ _ (List.getElem?_eq_getElem hi)
    · rw [e]
      exact ⟨_,around_stroke S one ⟨_,hc⟩ t⟩
    · rw [e]
      refine ⟨_,(around_stroke S one ⟨_,hc⟩ (toward dir t)).trans ?_⟩
      rw [S.meet hc,toward_twice]

end Rim

/-- The boundary map of a drawing: the end of each stroke minus its start. -/
def ends (G : Drawing) : (Fin G.strokes → ℤ) →ₗ[ℤ] (Fin G.vertices → ℤ) :=
  Fintype.linearCombination ℤ fun k =>
    Pi.single (G.attach (k,true)) 1 - Pi.single (G.attach (k,false)) 1

lemma rose_ends (n : ℕ) : ends (rose n) = 0 := by
  refine LinearMap.ext fun c => ?_
  simp [ends,Fintype.linearCombination_apply]

/-- The cellular groups of a bouquet of `n` circles. -/
lemma rose_groups (n : ℕ) :
    Answer (ends (rose n)) (0 : Null →ₗ[ℤ] (Fin n → ℤ)) Null (Fin n → ℤ) (Fin 1 → ℤ) := by
  rw [rose_ends]
  exact ⟨noCells _ _,freeResult _ _ _,freeResult _ _ _⟩

/-- What the calculation yields for a surface whose polygon has one corner and `L` pairs. -/
def BouquetGroups (X : Type) [TopologicalSpace X] (L : ℕ) : Prop :=
  Nonempty ((rose L).Point ≃ₕ X) ∧
  (∀ k, Nonempty (singular (rose L).Point k ≅ singular X k)) ∧
  Answer (ends (rose L)) (0 : Null →ₗ[ℤ] (Fin L → ℤ)) Null (Fin L → ℤ) (Fin 1 → ℤ)

theorem punctured_polygon (S : Seams w L first second dir) (one : OneCorner w) (L0 : 0 < L)
    (sf : Surface (Pasted [w])) {X : Type} [TopologicalSpace X] (e : X ≃ₜ Pasted [w]) (x : X) :
    BouquetGroups (Without x) L := by
  have ne : w ≠ [] := by
    rintro rfl
    exact absurd (S.at_first 0 L0) (by simp)
  letI : T2Space (Pasted [w]) := sf.1
  letI : ConnectedSpace (Pasted [w]) := one_connected w
  let q : D → Pasted [w] := tile [w] 0
  let c : Pasted [w] := q origin
  have dr := Radial.punctured q (tile_quotient w) (fun _ _ => fibers S) _ (around_rim S one ne L0)
  let A := {z : Without c | z.val ∈ range (around S one)}
  have outside : c ∉ range (around S one) := fun h => by
    have := (around_rim S one ne L0 origin).mp h
    simp [origin] at this
  let i : (rose L).Point → Without c := fun z =>
    ⟨around S one z,fun h => outside ⟨z,h⟩⟩
  have ci : Continuous i := (around S one).continuous.subtype_mk _
  have ii : Injective i := fun a b h => around_injective S one (congrArg Subtype.val h)
  have ri : range i = A := by
    ext z
    exact exists_congr fun a => Subtype.ext_iff
  let j : (rose L).Point ≃ₜ A :=
    (ci.isClosedEmbedding ii).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ri)
  obtain ⟨move,hm⟩ := homogeneous sf c (e x)
  let m := move.trans e.symm
  have mc : m c = x := by
    change e.symm (move c) = x
    rw [hm,e.symm_apply_apply]
  let transfer : Without c ≃ₜ Without x := m.subtype (fun y => by
    change y ≠ c ↔ m y ≠ x
    rw [← mc,m.injective.ne_iff])
  obtain ⟨r,hr,H⟩ := id dr
  let inc : C(A,Without c) := ⟨Subtype.val,continuous_subtype_val⟩
  let h : A ≃ₕ Without c := ⟨inc,r,by
    have : r.comp inc = ContinuousMap.id A := ContinuousMap.ext hr
    rw [this],H⟩
  let all := (j.toHomotopyEquiv.trans h).trans transfer.toHomotopyEquiv
  exact ⟨⟨all⟩,fun k => ⟨homologyIso all k⟩,rose_groups L⟩

end
end PuncturedPolygons

open Chapter04 Chapter04.Words Chapter05 PuncturedPolygons Radial

/-- Exercise 9.6, orientable surfaces of positive genus, punctured anywhere. -/
theorem exercise_9_6_handles {g : ℕ} (hg : 0 < g) {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ Pasted [HandleWord g]) (x : X) : BouquetGroups (Without x) (2*g) :=
  punctured_polygon (handle_seams g) (fun _ h => handle_corner (by rwa [handle_length] at h))
    (by omega) (p076_l05_models hg).1 e x
abbrev PuncturedOrientableSurfaceGroups := @exercise_9_6_handles

/-- Exercise 9.6, surfaces with crosscaps, punctured anywhere. -/
theorem exercise_9_6_crosscaps {n : ℕ} (hn : 0 < n) {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ Pasted [CrosscapWord n]) (x : X) : BouquetGroups (Without x) n :=
  punctured_polygon (crosscap_seams n) (fun _ h => crosscap_corner (by rwa [crosscap_length] at h))
    hn (p078_l10 hn).1 e x
abbrev PuncturedCrosscapSurfaceGroups := @exercise_9_6_crosscaps

end Kinsey.TopologyOfSurfaces.Chapter09
