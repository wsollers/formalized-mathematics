import Kinsey.TopologyOfSurfaces.Chapter05.PolygonClasses
import Kinsey.TopologyOfSurfaces.Chapter06.Reclassified
import Kinsey.TopologyOfSurfaces.Chapter06.SurfaceGroups
import Kinsey.TopologyOfSurfaces.Chapter09.Comparison
import Kinsey.TopologyOfSurfaces.Chapter09.LoopClasses

/-! The fundamental group tells the standard surfaces apart, as the homology groups do. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Set Topology Module Metric Chapter04 Chapter05 Chapter06 Chapter05.Differences
open Chapter04.Words Chapter05.EdgeValues
noncomputable section

private instance two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance three_prime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Every point of a surface has a simply connected open neighborhood. -/
lemma surface_tame {X : Type} [TopologicalSpace X] (h : Surface X) : LoopClasses.Tame X := fun x => by
  obtain ⟨U,hU,hx,⟨e⟩⟩ := h.2 x
  have : ContractibleSpace (Disc 2) :=
    (convex_ball (0 : Chapter02.Point 2) 1).contractibleSpace ⟨0,by simp⟩
  have : ContractibleSpace U := e.contractibleSpace
  exact ⟨U,hU,hx,inferInstance⟩

lemma surface_locally {X : Type} [TopologicalSpace X] (h : Surface X) :
    LocallyPathConnectedSpace X := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x V hV hx
  obtain ⟨U,hU,mem,⟨e⟩⟩ := h.2 x
  have : LocallyPathConnectedSpace (Disc 2) := isOpen_ball.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := e.isOpenEmbedding.locallyPathConnectedSpace
  have := (path_connected_basis (⟨x,mem⟩ : U)).mem_iff.mp
    (continuous_subtype_val.continuousAt (hV.mem_nhds hx))
  obtain ⟨W,⟨hW,path⟩,sub⟩ := this
  have m : Subtype.val '' W ∈ 𝓝 x := hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hW
  refine Filter.mem_of_superset m ((path.image continuous_subtype_val).subset_pathComponentIn
    ⟨⟨x,mem⟩,mem_of_mem_nhds hW,rfl⟩ ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact sub hy

/-- Isomorphic fundamental groups give equally many classes of local differences. -/
lemma surface_dimension {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y)
    {x : X} {y : Y} (e : definition_9_13 x ≃* definition_9_13 y) (K : Type*) [Field K] :
    finrank K (Differences.Classes X K) = finrank K (Differences.Classes Y K) := by
  haveI := hX.1; haveI := hY.1
  haveI := surface_locally hX; haveI := surface_locally hY
  haveI : PathConnectedSpace X := .of_locallyPathConnectedSpace
  haveI : PathConnectedSpace Y := .of_locallyPathConnectedSpace
  exact LoopClasses.same_dimension (surface_tame hX) (surface_tame hY) e

private lemma word_paired (a : Normal) : Paired a.word ∧ a.word ≠ [] := by
  have hp := a.positive
  rw [Normal.word]
  split_ifs with t g
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (hp t).ne'
    exact ⟨crosscap_paired _,hn ▸ crosscap_ne n⟩
  · refine ⟨?_,by simp⟩
    intro c
    by_cases h : c = 0
    · subst h; right; rfl
    · left; simp [tally,Ne.symm h]
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero g
    exact ⟨handle_paired _,hn ▸ handle_ne n⟩

/-- Class counts over the fields with two and three elements. -/
private lemma counts (a : Normal) :
    (a.twisted = true → finrank (ZMod 2) (Differences.Classes (Pasted [a.word]) (ZMod 2)) = a.genus ∧
      finrank (ZMod 3) (Differences.Classes (Pasted [a.word]) (ZMod 3)) + 1 ≤ a.genus) ∧
    (a.twisted = false →
      finrank (ZMod 2) (Differences.Classes (Pasted [a.word]) (ZMod 2)) = 2*a.genus ∧
      finrank (ZMod 3) (Differences.Classes (Pasted [a.word]) (ZMod 3)) = 2*a.genus) := by
  constructor
  · intro t
    have w : a.word = CrosscapWord a.genus := by simp [Normal.word,t]
    rw [w]
    exact ⟨crosscap_two (a.positive t),crosscap_odd (by decide) (a.positive t)⟩
  · intro t
    by_cases g : a.genus = 0
    · have w : a.word = [Mark.mk 0 true,Mark.mk 0 false] := by simp [Normal.word,t,g]
      rw [w,g]
      exact ⟨sphere_classes _,sphere_classes _⟩
    · have w : a.word = HandleWord a.genus := by simp [Normal.word,t,g]
      rw [w]
      exact ⟨handle_classes 2 (Nat.pos_of_ne_zero g),handle_classes 3 (Nat.pos_of_ne_zero g)⟩

/-- The fundamental group names the standard closed surface. -/
theorem loops_name_polygon {a b : Normal} (ha : a.holes = 0) (hb : b.holes = 0)
    (x : Pasted [a.word]) (y : Pasted [b.word]) :
    Nonempty (definition_9_13 x ≃* definition_9_13 y) ↔ a = b := by
  obtain ⟨sa,_,ca,_⟩ := polygon_surface (word_paired a).1 (word_paired a).2
  obtain ⟨sb,_,cb,_⟩ := polygon_surface (word_paired b).1 (word_paired b).2
  constructor
  · rintro ⟨e⟩
    have two := surface_dimension sa sb e (ZMod 2)
    have three := surface_dimension sa sb e (ZMod 3)
    have pa := counts a
    have pb := counts b
    rw [two,three] at pa
    obtain ⟨t,g,h,p⟩ := a
    obtain ⟨t',g',h',p'⟩ := b
    change h = 0 at ha
    change h' = 0 at hb
    subst ha hb
    rcases t with _ | _ <;> rcases t' with _ | _
    · obtain rfl : g = g' := by have := pa.2 rfl; have := pb.2 rfl; simp only at *; omega
      rfl
    · have := pa.2 rfl; have := pb.1 rfl; simp only at *; omega
    · have := pa.1 rfl; have := pb.2 rfl; simp only at *; omega
    · obtain rfl : g = g' := by have := pa.1 rfl; have := pb.1 rfl; simp only at *; omega
      rfl
  · rintro rfl
    haveI := surface_locally sa
    haveI : PathConnectedSpace (Pasted [a.word]) := .of_locallyPathConnectedSpace
    exact ⟨theorem_9_15_joined (PathConnectedSpace.somePath x y)⟩

/-! ### The cellular groups of the standard polygons

Each standard polygon has one face, one vertex after pasting, and the edges counted here. The
sphere is the polygon without edges. -/

def edges (a : Normal) : ℕ := if a.twisted then a.genus else 2*a.genus

/-- The boundary of multiples of the face. -/
def faceToEdges (a : Normal) : ℤ →ₗ[ℤ] (Fin (edges a) → ℤ) :=
  LinearMap.pi fun e => LinearMap.toSpanSingleton ℤ ℤ (tilt e (standard a))

/-- Every edge starts and ends at the only vertex. -/
abbrev FirstGroup (a : Normal) := Homology (0 : (Fin (edges a) → ℤ) →ₗ[ℤ] ℤ) (faceToEdges a)
abbrev SecondGroup (a : Normal) := Homology (faceToEdges a) (0 : Null →ₗ[ℤ] ℤ)

private lemma face_apply (a : Normal) (z : ℤ) (e : Fin (edges a)) :
    faceToEdges a z e = z * tilt e (standard a) := rfl

private lemma second_rank (a : Normal) :
    finrank ℤ (LinearMap.ker (faceToEdges a)) = if a.twisted then 0 else 1 := by
  rcases h : a.twisted with _ | _
  · have : faceToEdges a = 0 := LinearMap.ext fun z => funext fun e => by
      rw [face_apply,standard,h]
      simp only [Bool.false_eq_true,if_false,handles_level a.genus e.val,mul_zero]
      rfl
    rw [this,LinearMap.ker_zero,finrank_top]
    simp
  · have : LinearMap.ker (faceToEdges a) = ⊥ := by
      refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
      have p : 0 < edges a := by rw [edges,if_pos h]; exact a.positive h
      have := congrFun hz ⟨0,p⟩
      rw [face_apply,standard,if_pos h,crosscaps_tilt,if_pos (a.positive h)] at this
      change z*2 = 0 at this
      omega
    rw [this,finrank_bot]; rfl

/-- The ranks of the two groups of a standard polygon. -/
private lemma group_ranks (a : Normal) :
    finrank ℤ (SecondGroup a) = (if a.twisted then 0 else 1) ∧
    finrank ℤ (FirstGroup a) + 1 = edges a + finrank ℤ (SecondGroup a) := by
  have two := p148_l13 (faceToEdges a) (0 : Null →ₗ[ℤ] ℤ) (by simp)
  have one := p148_l13 (0 : (Fin (edges a) → ℤ) →ₗ[ℤ] ℤ) (faceToEdges a) (by simp)
  have sum := p148_l10 (faceToEdges a)
  rw [LinearMap.range_zero,finrank_bot,second_rank] at two
  rw [LinearMap.ker_zero,finrank_top,finrank_pi,Fintype.card_fin] at one
  rw [second_rank,finrank_self] at sum
  change _ = finrank ℤ (SecondGroup a) + 0 at two
  change _ = finrank ℤ (FirstGroup a) + _ at one
  constructor
  · omega
  · omega

/-- The cellular homology groups name the standard closed surface. -/
theorem groups_name_polygon {a b : Normal} (ha : a.holes = 0) (hb : b.holes = 0) :
    Nonempty (FirstGroup a ≃ₗ[ℤ] FirstGroup b) ∧ Nonempty (SecondGroup a ≃ₗ[ℤ] SecondGroup b) ↔
      a = b := by
  constructor
  · rintro ⟨⟨e⟩,⟨f⟩⟩
    have pa := group_ranks a
    have pb := group_ranks b
    rw [e.finrank_eq,f.finrank_eq] at pa
    have he : edges a = edges b := by omega
    have ht := pa.1.symm.trans pb.1
    obtain ⟨t,g,h,p⟩ := a
    obtain ⟨t',g',h',p'⟩ := b
    change h = 0 at ha
    change h' = 0 at hb
    subst ha hb
    rcases t with _ | _ <;> rcases t' with _ | _ <;> simp [edges] at he ht ⊢ <;> omega
  · rintro rfl
    exact ⟨⟨.refl _ _⟩,⟨.refl _ _⟩⟩

/-- The homology groups and the fundamental group are equally good at telling the standard
surfaces apart: either one agrees exactly when the surfaces are homeomorphic. -/
theorem p203_l22 {a b : Normal} (ha : a.holes = 0) (hb : b.holes = 0)
    (x : Pasted [a.word]) (y : Pasted [b.word]) :
    (Nonempty (definition_9_13 x ≃* definition_9_13 y) ↔
      Nonempty (Pasted [a.word] ≃ₜ Pasted [b.word])) ∧
    (Nonempty (FirstGroup a ≃ₗ[ℤ] FirstGroup b) ∧ Nonempty (SecondGroup a ≃ₗ[ℤ] SecondGroup b) ↔
      Nonempty (Pasted [a.word] ≃ₜ Pasted [b.word])) := by
  rw [p096_l07 ha hb]
  exact ⟨loops_name_polygon ha hb x y,groups_name_polygon ha hb⟩
abbrev HomologyAndLoopsEquallyGood := @p203_l22

/-- The fundamental group alone identifies a triangulated closed connected surface. -/
theorem loops_identify_surface {X Y : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    [TopologicalSpace Y] [ConnectedSpace Y] [T2Space Y] {m n m' n' : ℕ}
    (S : Triangulation (Fin m) (Fin n) X) (hS : TriangulatedSurface S)
    (T : Triangulation (Fin m') (Fin n') Y) (hT : TriangulatedSurface T) (x : X) (y : Y) :
    Nonempty (definition_9_13 x ≃* definition_9_13 y) ↔ Nonempty (X ≃ₜ Y) := by
  obtain ⟨a,ha,⟨e⟩⟩ := triangulated_normal S hS
  obtain ⟨b,hb,⟨f⟩⟩ := triangulated_normal T hT
  obtain ⟨u⟩ := p201_l20 e x
  obtain ⟨v⟩ := p201_l20 f y
  constructor
  · rintro ⟨g⟩
    obtain rfl := (loops_name_polygon ha hb (e x) (f y)).mp ⟨(u.symm.trans g).trans v⟩
    exact ⟨e.trans f.symm⟩
  · rintro ⟨g⟩
    obtain rfl := (p096_l07 ha hb).mp ⟨(e.symm.trans g).trans f⟩
    obtain ⟨w⟩ := (loops_name_polygon ha ha (e x) (f y)).mpr rfl
    exact ⟨(u.trans w).trans v.symm⟩

end
end Kinsey.TopologyOfSurfaces.Chapter09
