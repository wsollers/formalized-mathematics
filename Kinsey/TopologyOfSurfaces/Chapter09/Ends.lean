import Kinsey.TopologyOfSurfaces.Chapter08.Staircase
import Kinsey.TopologyOfSurfaces.Chapter09.Slices

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter07 Chapter08 Chapter08.Frame Chapter08.Staircase Set unitInterval
open scoped Classical
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- The weights agree on the copy, and its vertices span exactly the copy.
structure FullFace (K : Frame X) (L : Frame Y) (f : X → Y) (i : K.V → L.V) : Prop where
  inj : Function.Injective i
  coord : ∀ x v, L.w (f x) (i v) = K.w x v
  onCopy : ∀ x, ∀ v ∈ L.active (f x), v ∈ range i
  full : ∀ y, (∀ v ∈ L.active y, v ∈ range i) → y ∈ range f

namespace FullFace
variable {K : Frame X} {L : Frame Y} {f : X → Y} {i : K.V → L.V}
    (h : FullFace K L f i)

include h in
lemma activeImage (x : X) : L.active (f x) = (K.active x).image i := by
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨v,rfl⟩ := h.onCopy x w hw
    exact ⟨v,by simpa only [mem_active,h.coord] using hw,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    simpa only [mem_active,h.coord] using hv

def tile (s : K.Tile) : L.Tile :=
  ⟨s.val.image i,by
    obtain ⟨x,hx⟩ := s.property
    exact ⟨f x,(h.activeImage x).trans (congrArg (Finset.image i) hx)⟩⟩

lemma member (s : K.Tile) (v : K.V) : i v ∈ (h.tile s).val ↔ v ∈ s.val := by
  change i v ∈ s.val.image i ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨u,hu,e⟩ => h.inj e ▸ hu,fun hv => ⟨v,hv,rfl⟩⟩

lemma tileCoord (s : K.Tile) (x : X) : L.weights (f x) (h.tile s) = K.weights x s := by
  have low : floorIn (h.tile s) (f x) = floorIn s x := by
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun v hv => ?_
      rw [← h.coord x v]
      exact inside (s := h.tile s) ((h.member s v).mpr hv) _
    · refine Finset.le_inf' _ _ fun w hw => ?_
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      rw [h.coord]
      exact inside (s := s) hv x
  have high : ceilOut (h.tile s) (f x) = ceilOut s x := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun w _ => ?_
      by_cases hit : w ∈ range i
      · obtain ⟨v,rfl⟩ := hit
        simpa only [h.member,h.coord] using outside s v x
      · have zero : L.w (f x) w = 0 :=
          (le_of_not_gt fun hw => hit (h.onCopy x w ((L.mem_active _ _).mpr hw))).antisymm
            (L.nn _ _)
        simpa [zero] using outer_nn s x
    · refine Finset.sup'_le _ _ fun v _ => ?_
      simpa only [h.member,h.coord] using outside (h.tile s) (i v) (f x)
  have size : (h.tile s).val.card = s.val.card := Finset.card_image_of_injective _ h.inj
  rw [weights,weights,gap,gap,low,high,size]

-- A face of the larger complex seen on the copy is the image of an
-- actual face, not just a set of labels in the smaller vertex type.
lemma liftTile (x : X) (t : L.Tile) (ht : t ∈ L.sd.active (f x)) :
    t ∈ range h.tile := by
  obtain ⟨y,hy⟩ := t.property
  obtain ⟨u,rfl⟩ := h.full y (by
    rw [hy]
    exact fun w hw => h.onCopy x w (oldFace (K := L) (x := f x) (s := t) ht hw))
  exact ⟨⟨K.active u,u,rfl⟩,Subtype.ext ((h.activeImage u).symm.trans hy)⟩

lemma subdivide : FullFace K.sd L.sd f h.tile where
  inj := by
    intro s t eq
    apply Subtype.ext
    ext v
    rw [← h.member s v,← h.member t v,eq]
  coord x s := h.tileCoord s x
  onCopy := h.liftTile
  full := by
    intro y hy
    apply h.full y
    intro w hw
    obtain ⟨s,level,lo,hi⟩ := reaches (K := L) ((L.mem_active y w).mp hw)
    have live : s ∈ L.sd.active y :=
      (in_sd s y).mpr ((gap_pos s y).mpr (by rw [lo]; exact hi))
    have hit := (level w).mpr le_rfl
    obtain ⟨t,rfl⟩ := hy s live
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp hit
    exact ⟨v,e⟩

include h in
lemma iterate (k : ℕ) : ∃ j, FullFace (K.iter k) (L.iter k) f j := by
  induction k with
  | zero => exact ⟨i,h⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨hj.tile,hj.subdivide⟩

end FullFace

variable (K : Frame X) [LinearOrder K.V]

lemma endFace (e : Bool) : FullFace K (triangulation K)
    (fun x => (endTime e,x)) (fun v => (v,e)) where
  inj := by intro v w h; exact congrArg Prod.fst h
  coord x v := by
    change weight K (endTime e,x) (v,e) = _
    rw [endpoint,if_pos rfl]
  onCopy := by
    rintro x ⟨v,b⟩ h
    rw [mem_active] at h
    change 0 < weight K (endTime e,x) (v,b) at h
    rw [endpoint] at h
    by_cases eq : b = e
    · exact ⟨v,by rw [eq]⟩
    · simp [eq] at h
  full := by
    intro z h
    have off (v : K.V) (b : Bool) (ne : b ≠ e) : weight K z (v,b) = 0 := by
      refine le_antisymm (le_of_not_gt fun pos => ?_) (nonneg K _ _)
      obtain ⟨u,eq⟩ := h (v,b) (((triangulation K).mem_active z (v,b)).mpr pos)
      exact ne (congrArg Prod.snd eq.symm)
    refine ⟨z.2,Prod.ext (Subtype.ext ?_) rfl⟩
    change (endTime e).val = z.1.val
    rw [← heightMass K z]
    cases e
    · have zero (v : K.V) : weight K z (top v) = 0 := off v true (by decide)
      simp [zero,endTime]
    · have eq (v : K.V) : weight K z (top v) = K.w z.2 v := by
        simpa [bottom,off v false (by decide)] using baseMass K z v
      simp [eq,K.total,endTime]

-- The end triangulation, including its barycentric coordinates, agrees
-- at every depth (Theorem 9.2, p. 186).
theorem p192_l11 (e : Bool) (k : ℕ) :
    ∃ i, FullFace (K.iter k) ((triangulation K).iter k) (fun x => (endTime e,x)) i :=
  (endFace K e).iterate k
abbrev SubdivisionOnBothEnds := @p192_l11

lemma FullFace.approx {M : Frame X} {N : Frame Y} {f : X → Y} {i : M.V → N.V}
    (hi : FullFace M N f i) (hf : Continuous f) : Approximates M.support N.support f i := by
  apply p184_l22 hf
  rintro v _ ⟨x,hx,rfl⟩
  change i v ∈ N.active (f x)
  rw [hi.activeImage x]
  exact Finset.mem_image_of_mem i hx

end
end Kinsey.TopologyOfSurfaces.Chapter09
