import Kinsey.TopologyOfSurfaces.Chapter04.CornerDisc
import Kinsey.TopologyOfSurfaces.Chapter10.Rooms

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter03 Chapter04 Set Metric Topology
noncomputable section

namespace RoomSectors

private def Clear (c : I) (r : ℝ) :=
  (c ≠ 0 → r < c.val) ∧ (c ≠ 1 → r < 1 - c.val)

private lemma clearance (c : I) : ∃ r > 0, Clear c r := by
  by_cases h : c = 0 ∨ c = 1
  · rcases h with rfl | rfl <;> exact ⟨1/2,by norm_num,by norm_num [Clear]⟩
  have lo : 0 < c.val := lt_of_le_of_ne c.property.1 fun e => h (.inl (Subtype.ext e.symm))
  have hi : c.val < 1 := lt_of_le_of_ne c.property.2 fun e => h (.inr (Subtype.ext e))
  exact ⟨min c.val (1-c.val) / 2,half_pos (lt_min lo (sub_pos.mpr hi)),
    fun _ => by linarith [min_le_left c.val (1-c.val)],
    fun _ => by linarith [min_le_right c.val (1-c.val)]⟩

private lemma Clear.shrink {c : I} {r s : ℝ} (h : Clear c r) (le : s ≤ r) : Clear c s :=
  ⟨fun h₀ => le.trans_lt (h.1 h₀),fun h₁ => le.trans_lt (h.2 h₁)⟩

/-- Only coordinates on a face impose a sign on the displacement. -/
def inward (a : I) (t : ℝ) := (a = 0 → 0 ≤ t) ∧ (a = 1 → t ≤ 0)

private lemma fits {c a : I} {r t : ℝ} (hr : r < 1/2) (hc : Clear c r)
    (ha : ends a c) (ht : |t| ≤ r) :
    (∃ q : I, q.val = a.val+t) ↔ inward a t := by
  constructor
  · rintro ⟨q,hq⟩
    constructor
    · rintro rfl
      simpa [hq] using q.property.1
    · rintro rfl
      simpa [hq] using q.property.2
  · intro h
    have safe : Clear a r := by
      rcases ha with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hc
      · simp [Clear] <;> linarith
      · simp [Clear] <;> linarith
    rw [abs_le] at ht
    refine ⟨⟨a.val+t,?_,?_⟩,rfl⟩
    · by_cases e : a = 0
      · simpa [e] using h.1 e
      · linarith [safe.1 e]
    · by_cases e : a = 1
      · simpa [e] using h.2 e
      · linarith [safe.2 e]

private lemma locate {c : I} {r t : ℝ} (hr : r < 1/2) (hc : Clear c r)
    (ht : |t| ≤ r) (q : I) :
    Wrap (c.val+t) = loopMap q ↔ ∃ a : I, ends a c ∧ q.val = a.val+t := by
  by_cases e : c = 0 ∨ c = 1
  · have shift : Wrap (1+t) = Wrap t :=
      ((p059_l08 _ _).mpr ⟨1,by norm_num; ring⟩).symm
    rcases e with rfl | rfl
    · simpa [ends] using Seam.nearCorner (ht.trans_lt hr) q
    · simpa [ends,shift,or_comm] using Seam.nearCorner (ht.trans_lt hr) q
  rw [not_or] at e
  have lo : 0 < c.val+t := by linarith [hc.1 e.1,(abs_le.mp ht).1]
  have hi : c.val+t < 1 := by linarith [hc.2 e.2,(abs_le.mp ht).2]
  let u : I := ⟨c.val+t,lo.le,hi.le⟩
  constructor
  · intro h
    refine ⟨c,.inl rfl,?_⟩
    rcases (loop_ker u q).mp h with eq | ⟨eq,_⟩ | ⟨eq,_⟩
    · exact congrArg Subtype.val eq.symm
    · exact (lo.ne' (congrArg Subtype.val eq)).elim
    · exact (hi.ne (congrArg Subtype.val eq)).elim
  · rintro ⟨a,ha,hq⟩
    exact Seam.translated ha hq

abbrev Vector := Chapter02.Point 3

def offset (a q : Room) : Vector :=
  WithLp.toLp 2 ![q.1.val-a.1.val,q.2.1.val-a.2.1.val,q.2.2.val-a.2.2.val]

private lemma offset_eq (a q : Room) (v : Vector) :
    offset a q = v ↔ q.1.val = a.1.val + v 0 ∧
      q.2.1.val = a.2.1.val + v 1 ∧ q.2.2.val = a.2.2.val + v 2 := by
  constructor
  · intro h
    rw [← h]
    refine ⟨?_,?_,?_⟩ <;> simp [offset] <;> ring
  · rintro ⟨hx,hy,hz⟩
    ext i
    fin_cases i <;> simp [offset,hx,hy,hz] <;> ring

def sector (a : Room) : Set Vector :=
  {v | inward a.1 (v 0) ∧ inward a.2.1 (v 1) ∧ inward a.2.2 (v 2)}

def project (p : Room) (v : Vector) : T3 :=
  walk (p.1.val + v 0) (p.2.1.val + v 1) (p.2.2.val + v 2)

private def coordinates (p : Room) : Vector ≃ₜ ℝ × ℝ × ℝ where
  toFun v := (p.1.val + v 0,p.2.1.val + v 1,p.2.2.val + v 2)
  invFun x := WithLp.toLp 2 ![x.1-p.1.val,x.2.1-p.2.1.val,x.2.2-p.2.2.val]
  left_inv v := by ext i; fin_cases i <;> simp <;> ring
  right_inv x := by ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

private lemma samePoint {p : Room} {r : ℝ} (hr : r < 1/2)
    {u v : Vector} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (h : project p u = project p v) : u = v := by
  have same (i : Fin 3) {c : ℝ} (e : Wrap (c+u i) = Wrap (c+v i)) : u i = v i :=
    Seam.smallTurn ((Seam.bound hu i).trans_lt hr) ((Seam.bound hv i).trans_lt hr) e
  simp only [project,walk,Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact same 0 h.1
  · exact same 1 h.2.1
  · exact same 2 h.2.2

private lemma commonSide {a b : I} {t : ℝ} (h : ends a b) (ha : inward a t) :
    inward b t ↔ (a ≠ b → t = 0) := by
  rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [ha]
  · simp [inward] at ha ⊢
    exact ⟨fun h => le_antisymm h ha,fun h => h.le⟩
  · simp [inward] at ha ⊢
    exact ⟨fun h => le_antisymm ha h,fun h => h.ge⟩

/-- The same displacement parametrizes the open ball, the solid and its
spherical link. Changing a representative changes a sign constraint;
the overlap lies exactly on the corresponding coordinate plane. -/
structure AssemblyAt (p : Room) (r : ℝ) : Prop where
  center : project p 0 = roomMap p
  chart : IsOpenEmbedding ((ball 0 r).restrict (project p))
  solid : IsEmbedding ((closedBall 0 r).restrict (project p))
  link : IsEmbedding ((sphere 0 r).restrict (project p))
  lifts : ∀ v, ‖v‖ ≤ r → ∀ q, project p v = roomMap q ↔
    ∃ a, roomMap a = roomMap p ∧ offset a q = v
  pieces : ∀ a, roomMap a = roomMap p → ∀ v, ‖v‖ ≤ r →
    ((∃ q, offset a q = v) ↔ v ∈ sector a)
  cover : ∀ v, ‖v‖ ≤ r → ∃ a, roomMap a = roomMap p ∧ v ∈ sector a
  overlap : ∀ a b, roomMap a = roomMap p → roomMap b = roomMap p →
    ∀ v ∈ sector a, v ∈ sector b ↔
      (a.1 ≠ b.1 → v 0 = 0) ∧ (a.2.1 ≠ b.2.1 → v 1 = 0) ∧ (a.2.2 ≠ b.2.2 → v 2 = 0)

private lemma assemble (p : Room) : ∃ r > 0, AssemblyAt p r := by
  obtain ⟨x,hx,cx⟩ := clearance p.1
  obtain ⟨y,hy,cy⟩ := clearance p.2.1
  obtain ⟨z,hz,cz⟩ := clearance p.2.2
  let r := min (1/4 : ℝ) (min x (min y z))
  have hr : r < 1/2 := (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/4 < 1/2)
  have le : r ≤ min x (min y z) := min_le_right _ _
  have lx := cx.shrink (le.trans (min_le_left _ _))
  have ly := cy.shrink ((le.trans (min_le_right _ _)).trans (min_le_left _ _))
  have lz := cz.shrink ((le.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hc : Continuous (project p) := (figure_3_7.2.continuous.prodMap
    (figure_3_7.2.continuous.prodMap figure_3_7.2.continuous)).comp (coordinates p).continuous
  have ho : IsOpenMap (project p) := (figure_3_7.1.prodMap
    (figure_3_7.1.prodMap figure_3_7.1)).comp (coordinates p).isOpenMap
  have lifts (v : Vector) (hv : ‖v‖ ≤ r) (q : Room) :
      project p v = roomMap q ↔ ∃ a, roomMap a = roomMap p ∧ offset a q = v := by
    simp only [project,walk,roomMap,Prod.mk.injEq,locate hr lx (Seam.bound hv 0),
      locate hr ly (Seam.bound hv 1),locate hr lz (Seam.bound hv 2),loop_ker,offset_eq]
    constructor
    · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,⟨c,hc',ec⟩⟩
      exact ⟨(a,b,c),⟨ha,hb,hc'⟩,ea,eb,ec⟩
    · rintro ⟨a,⟨ha,hb,hc'⟩,ea,eb,ec⟩
      exact ⟨⟨_,ha,ea⟩,⟨_,hb,eb⟩,⟨_,hc',ec⟩⟩
  have pieces (a : Room) (ha : roomMap a = roomMap p) (v : Vector) (hv : ‖v‖ ≤ r) :
      (∃ q, offset a q = v) ↔ v ∈ sector a := by
    obtain ⟨h₁,h₂,h₃⟩ := (example_10_18_quotient.1 _ _).mp ha
    simp only [sector,mem_setOf_eq,offset_eq,← fits hr lx h₁ (Seam.bound hv 0),
      ← fits hr ly h₂ (Seam.bound hv 1),← fits hr lz h₃ (Seam.bound hv 2)]
    exact ⟨fun ⟨q,e,f,g⟩ => ⟨⟨q.1,e⟩,⟨q.2.1,f⟩,⟨q.2.2,g⟩⟩,
      fun ⟨⟨a,e⟩,⟨b,f⟩,⟨c,g⟩⟩ => ⟨(a,b,c),e,f,g⟩⟩
  refine ⟨r,by unfold r; positivity,by simp [project,walk,roomMap,loopMap],
    .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_
      (ho.restrict isOpen_ball),?_,?_,lifts,pieces,?_,?_⟩
  · exact fun u v h => Subtype.ext (samePoint hr (mem_ball_zero_iff.mp u.property).le
      (mem_ball_zero_iff.mp v.property).le h)
  · letI : CompactSpace ↥(closedBall (0 : Vector) r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    refine (Continuous.isClosedEmbedding (hc.comp continuous_subtype_val) ?_).isEmbedding
    exact fun u v h => Subtype.ext (samePoint hr (mem_closedBall_zero_iff.mp u.property)
      (mem_closedBall_zero_iff.mp v.property) h)
  · letI : CompactSpace ↥(sphere (0 : Vector) r) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    refine (Continuous.isClosedEmbedding (hc.comp continuous_subtype_val) ?_).isEmbedding
    exact fun u v h => Subtype.ext (samePoint hr (mem_sphere_zero_iff_norm.mp u.property).le
      (mem_sphere_zero_iff_norm.mp v.property).le h)
  · intro v hv
    obtain ⟨q,hq⟩ := room_onto (project p v)
    obtain ⟨a,ha,eq⟩ := (lifts v hv q).mp hq.symm
    exact ⟨a,ha,(pieces a ha v hv).mp ⟨q,eq⟩⟩
  · intro a b ha hb v hv
    obtain ⟨e,f,g⟩ := (example_10_18_quotient.1 _ _).mp (ha.trans hb.symm)
    exact and_congr (commonSide e hv.1)
      (and_congr (commonSide f hv.2.1) (commonSide g hv.2.2))

open scoped Classical in
def faceCount (p : Room) : ℕ :=
  (if atEnd p.1 then 1 else 0) + (if atEnd p.2.1 then 1 else 0) +
    (if atEnd p.2.2 then 1 else 0)

def assembledFrom (p : Room) (n : ℕ) :=
  Nat.card {a : Room // roomMap a = roomMap p} = n ∧ ∃ r > 0, AssemblyAt p r

lemma census (p : Room) : assembledFrom p (2 ^ faceCount p) := by
  refine ⟨?_,assemble p⟩
  rw [p220_l03]
  by_cases x : atEnd p.1 <;> by_cases y : atEnd p.2.1 <;> by_cases z : atEnd p.2.2 <;>
    norm_num [faceCount,x,y,z]

end RoomSectors

open RoomSectors

theorem figure_10_17 (p : Room) :
    (faceCount p = 0 → assembledFrom p 1) ∧ (faceCount p = 1 → assembledFrom p 2) := by
  constructor <;> intro h <;> simpa [h] using census p
abbrev InteriorBallAndTwoHalfBalls := figure_10_17

theorem figure_10_18 (p : Room) (h : faceCount p = 2) : assembledFrom p 4 := by
  have h' := census p
  rw [h] at h'
  exact h'
abbrev FourQuarterBallsAndSphericalLunes := figure_10_18

theorem p222_l04 (p : Room) (h : roomMap p = roomMap (0,0,0)) : assembledFrom p 8 := by
  obtain ⟨x,y,z⟩ := (figure_10_20 _).mp h
  have h' : faceCount p = 3 := by norm_num [faceCount,x,y,z]
  have count := census p
  rw [h'] at count
  exact count
abbrev EightOctantsAndSphericalTriangles := p222_l04

end
end Kinsey.TopologyOfSurfaces.Chapter10
