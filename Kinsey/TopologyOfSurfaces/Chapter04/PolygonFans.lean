import Kinsey.TopologyOfSurfaces.Chapter04.SecondSubdivision
import Kinsey.TopologyOfSurfaces.Chapter04.Pasting

/-! Each polygon of a pasted space is divided into triangles from a new center, one for every side.
The triangles, glued as the sides of the polygons are, give back the same space. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric Bary
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- The point at distance `r` from the center, in the direction of rim position `x`. -/
def ray (N : ℕ) (x : ℝ) (r : I) : D := polar (Wrap (x/N),r)

def reach (a : Tri) : I := ⟨a.val 0+a.val 1,by
  have := a.property.1 0; have := a.property.1 1; have := a.property.1 2
  have s := a.property.2
  rw [Fin.sum_univ_three] at s
  constructor <;> linarith⟩

/-- Triangle `i` of the fan: its first two corners are the ends of side `i`, the last the center. -/
def sector (N i : ℕ) (a : Tri) : D := ray N (i+a.val 1/(a.val 0+a.val 1)) (reach a)

lemma ray_zero (N : ℕ) (x y : ℝ) : ray N x 0 = ray N y 0 := Subtype.ext (by simp [ray,polar])

lemma ray_one (N : ℕ) (x : ℝ) : ray N x 1 = post N x := Subtype.ext (by
  simp [ray,polar,post,Chapter01.rim])

lemma ray_period {N : ℕ} (hN : 0 < N) (r : I) : ray N N r = ray N 0 r := by
  have : (N:ℝ) ≠ 0 := by positivity
  rw [ray,ray,div_self this,zero_div,p057_l18.1,p057_l18.2.2.2.1]

lemma ray_next {N i : ℕ} (hi : i < N) (r : I) : ray N (i+1) r = ray N ((i+1)%N : ℕ) r := by
  rcases Nat.lt_or_ge (i+1) N with h | h
  · rw [Nat.mod_eq_of_lt h]; push_cast; rfl
  · obtain rfl : N = i+1 := by omega
    rw [Nat.mod_self,Nat.cast_zero,← ray_period (Nat.succ_pos i) r]
    push_cast; rfl

lemma ray_cont (N : ℕ) : Continuous fun p : ℝ × I => ray N p.1 p.2 :=
  polar_cont.comp ((wrap_cont.comp (continuous_fst.div_const _)).prodMk continuous_snd)

lemma ray_norm (N : ℕ) (x : ℝ) (r : I) : ‖(ray N x r).val‖ = r.val := polar_norm _

lemma sector_cont (N i : ℕ) : Continuous (sector N i) := by
  have c (m : Fin 3) : Continuous fun a : Tri => a.val m :=
    (continuous_apply m).comp continuous_subtype_val
  have rc : Continuous reach := ((c 0).add (c 1)).subtype_mk _
  refine continuous_iff_continuousAt.mpr fun a => ?_
  by_cases h : a.val 0+a.val 1 = 0
  · have z : (sector N i a).val = 0 := by
      rw [← norm_eq_zero]
      exact (ray_norm _ _ _).trans h
    refine tendsto_subtype_rng.mpr ?_
    rw [z]
    refine squeeze_zero_norm (a := fun a : Tri => a.val 0+a.val 1)
      (fun a => (ray_norm _ _ _).le) ?_
    rw [← h]
    exact ((c 0).add (c 1)).continuousAt
  · exact (ray_cont N).continuousAt.comp (f := fun a : Tri =>
      ((i:ℝ)+a.val 1/(a.val 0+a.val 1),reach a))
      ((continuousAt_const.add ((c 1).continuousAt.div ((c 0).add (c 1)).continuousAt h)).prodMk
        rc.continuousAt)

lemma sector_left (N i : ℕ) {a : Tri} (h : a.val 1 = 0) {r : I} (hr : r.val+a.val 2 = 1) :
    sector N i a = ray N i r := by
  have s := a.property.2
  rw [Fin.sum_univ_three] at s
  have q : reach a = r := Subtype.ext (by simp only [reach]; linarith)
  rw [sector,q,h,zero_div,add_zero]

lemma sector_right (N i : ℕ) {a : Tri} (h : a.val 0 = 0) {r : I} (hr : r.val+a.val 2 = 1) :
    sector N i a = ray N (i+1) r := by
  have s := a.property.2
  rw [Fin.sum_univ_three] at s
  have q : reach a = r := Subtype.ext (by simp only [reach]; linarith)
  rw [sector,q]
  by_cases z : a.val 1 = 0
  · obtain rfl : r = 0 := Subtype.ext (by change _ = (0:ℝ); linarith)
    exact ray_zero _ _ _
  · rw [h,zero_add,div_self z]

lemma sector_rim (N i : ℕ) (t : I) : sector N i (Bary.span 0 1 t) = Words.side N i t := by
  have e0 : (Bary.span 0 1 t).val 0 = 1-t.val := by simp [Bary.span]
  have e1 : (Bary.span 0 1 t).val 1 = t.val := by simp [Bary.span]
  have r : reach (Bary.span 0 1 t) = 1 := Subtype.ext (by
    change (Bary.span 0 1 t).val 0+(Bary.span 0 1 t).val 1 = 1
    rw [e0,e1]; ring)
  rw [sector,r,ray_one,e0,e1,sub_add_cancel,div_one]
  rfl

lemma sector_onto {N : ℕ} (hN : 0 < N) (z : D) : ∃ i < N, ∃ a, sector N i a = z := by
  obtain ⟨⟨w,r⟩,rfl⟩ := polar_surj z
  obtain ⟨x,x0,x1,hx⟩ := rim_position hN w
  have hw : Wrap (x/N) = w := rim_inj hx
  obtain ⟨i,hi,s,hs⟩ : ∃ i < N, ∃ s : I, x = i+s.val := by
    rcases x1.lt_or_eq with h | h
    · refine ⟨⌊x⌋₊,(Nat.floor_lt x0).mpr h,⟨x-⌊x⌋₊,?_,?_⟩,by simp⟩
      · exact sub_nonneg.mpr (Nat.floor_le x0)
      · linarith [Nat.lt_floor_add_one x]
    · refine ⟨N-1,by omega,1,?_⟩
      rw [h,Nat.cast_sub hN]
      simp
  have r0 := r.property.1; have r1 := r.property.2
  have s0 := s.property.1; have s1 := s.property.2
  have e : r.val*(1-s.val)+r.val*s.val = r.val := by ring
  have mem : ![r.val*(1-s.val),r.val*s.val,1-r.val] ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun m => ?_,?_⟩
    · fin_cases m
      exacts [mul_nonneg r0 (by linarith),mul_nonneg r0 s0,by simpa using r1]
    · rw [Fin.sum_univ_three]; simp; ring
  refine ⟨i,hi,⟨_,mem⟩,?_⟩
  · have q : reach ⟨_,mem⟩ = r := Subtype.ext e
    change ray N (i+r.val*s.val/(r.val*(1-s.val)+r.val*s.val)) _ = _
    rw [q,e]
    by_cases z : r.val = 0
    · obtain rfl : r = 0 := Subtype.ext z
      exact Subtype.ext (by simp [ray,polar])
    · rw [mul_div_cancel_left₀ _ z,← hs,ray,hw]

/-- Two sectors meet only along a common spoke or at the center. -/
lemma sector_same {N i j : ℕ} (hi : i < N) (hj : j < N) {a b : Tri}
    (h : sector N i a = sector N j b) : a.val 2 = b.val 2 ∧ (a.val 2 = 1 ∨ (i = j ∧ a = b) ∨
      (a.val 0 = 0 ∧ b.val 1 = 0 ∧ (i+1)%N = j) ∨ (a.val 1 = 0 ∧ b.val 0 = 0 ∧ (j+1)%N = i)) := by
  have sa := a.property.2
  have sb := b.property.2
  rw [Fin.sum_univ_three] at sa sb
  have a0 := a.property.1 0; have a1 := a.property.1 1
  have b0 := b.property.1 0; have b1 := b.property.1 1
  have e : a.val 0+a.val 1 = b.val 0+b.val 1 := by
    have := congrArg (fun z : D => ‖z.val‖) h
    exact (ray_norm _ _ _).symm.trans (this.trans (ray_norm _ _ _))
  refine ⟨by linarith,?_⟩
  by_cases z : a.val 0+a.val 1 = 0
  · left; linarith
  right
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hi
  have pos : 0 < a.val 0+a.val 1 := lt_of_le_of_ne (by linarith) (Ne.symm z)
  let s : I := ⟨a.val 1/(a.val 0+a.val 1),by positivity,(div_le_one pos).mpr (by linarith)⟩
  let t : I := ⟨b.val 1/(b.val 0+b.val 1),by positivity,(div_le_one (e ▸ pos)).mpr (by linarith)⟩
  have hs : a.val 1 = s.val*(a.val 0+a.val 1) := (div_mul_cancel₀ _ z).symm
  have ht : b.val 1 = t.val*(a.val 0+a.val 1) := by rw [e]; exact (div_mul_cancel₀ _ (e ▸ z)).symm
  have w : Wrap ((i+s.val)/N) = Wrap ((j+t.val)/N) := by
    have := congrArg (fun z : D => z.val) h
    change ((a.val 0+a.val 1 : ℝ):ℂ)*_ = ((b.val 0+b.val 1 : ℝ):ℂ)*_ at this
    replace this := this.trans (congrArg (fun r : ℝ => (r:ℂ)*_) e.symm)
    have z' : ((a.val 0+a.val 1 : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z
    exact Subtype.ext (mul_left_cancel₀ z' this)
  have bs := side_bounds hi s
  have bt := side_bounds hj t
  have s0 := s.property.1; have s1 := s.property.2
  have t0 := t.property.1; have t1 := t.property.2
  have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have cross {p q : ℕ} {u v : ℝ} (v0 : 0 ≤ v) (u1 : u ≤ 1) (pq : p < q) (g : (p:ℝ)+u = q+v) :
      q = p+1 ∧ u = 1 ∧ v = 0 := by
    have k : (p:ℝ)+1 ≤ q := by exact_mod_cast pq
    have k' : (q:ℝ) = (p+1 : ℕ) := by push_cast; linarith
    exact ⟨by exact_mod_cast k',by linarith,by linarith⟩
  rcases (loop_ker ⟨_,div_nonneg bs.1 hN.le,(div_le_one hN).mpr bs.2⟩
    ⟨_,div_nonneg bt.1 hN.le,(div_le_one hN).mpr bt.2⟩).mp w with g | ⟨g,g'⟩ | ⟨g,g'⟩
  · have g : (i:ℝ)+s.val = j+t.val := (div_left_inj' hN.ne').mp (congrArg Subtype.val g)
    rcases lt_trichotomy i j with l | l | l
    · obtain ⟨x,y,x'⟩ := cross t0 s1 l g
      refine .inr (.inl ⟨?_,?_,?_⟩)
      · rw [y,one_mul] at hs; linarith
      · rw [ht,x',zero_mul]
      · rw [← x,Nat.mod_eq_of_lt hj]
    · subst l
      have st : s.val = t.val := by linarith
      have x : a.val 1 = b.val 1 := by rw [hs,ht,st]
      exact .inl ⟨rfl,tri_ext (by linarith) x (by linarith)⟩
    · obtain ⟨x,y,x'⟩ := cross s0 t1 l g.symm
      refine .inr (.inr ⟨?_,?_,?_⟩)
      · rw [hs,x',zero_mul]
      · rw [y,one_mul] at ht; linarith
      · rw [← x,Nat.mod_eq_of_lt hi]
  · have g : ((i:ℝ)+s.val)/N = 0 := congrArg Subtype.val g
    have g' : ((j:ℝ)+t.val)/N = 1 := congrArg Subtype.val g'
    rw [div_eq_zero_iff,or_iff_left hN.ne'] at g
    rw [div_eq_one_iff_eq hN.ne'] at g'
    have x : s.val = 0 := by linarith
    have y : t.val = 1 := by linarith
    have iz : i = 0 := by exact_mod_cast (show (i:ℝ) = 0 by linarith)
    have jn : j+1 = N := by exact_mod_cast (show (j:ℝ)+1 = N by linarith)
    refine .inr (.inr ⟨?_,?_,?_⟩)
    · rw [hs,x,zero_mul]
    · rw [y,one_mul] at ht; linarith
    · rw [jn,Nat.mod_self,iz]
  · have g : ((i:ℝ)+s.val)/N = 1 := congrArg Subtype.val g
    have g' : ((j:ℝ)+t.val)/N = 0 := congrArg Subtype.val g'
    rw [div_eq_zero_iff,or_iff_left hN.ne'] at g'
    rw [div_eq_one_iff_eq hN.ne'] at g
    have x : s.val = 1 := by linarith
    have y : t.val = 0 := by linarith
    have jz : j = 0 := by exact_mod_cast (show (j:ℝ) = 0 by linarith)
    have n : i+1 = N := by exact_mod_cast (show (i:ℝ)+1 = N by linarith)
    refine .inr (.inl ⟨?_,?_,?_⟩)
    · rw [x,one_mul] at hs; linarith
    · rw [ht,y,zero_mul]
    · rw [n,Nat.mod_self,jz]

/-! ### The fan pattern -/

section Pattern
variable (W : List Word) [Nonempty (Pasted W)]

abbrev Slice := Σ j : Fin W.length, Fin (W.get j).length

def follow (f : Slice W) : Slice W := ⟨f.1,⟨(f.2.val+1)%(W.get f.1).length,
  Nat.mod_lt _ (Nat.zero_lt_of_lt f.2.isLt)⟩⟩

def letter (f : Slice W) : Mark := (W.get f.1).get f.2

omit [Nonempty (Pasted W)] in
lemma letter_at (f : Slice W) : (W.get f.1)[f.2.val]? =
    some ⟨(letter W f).label,(letter W f).along⟩ := List.getElem?_eq_getElem f.2.isLt

lemma letter_read (f : Slice W) (t : I) : tile W f.1 (Words.side (W.get f.1).length f.2 t) =
    edge W (letter W f).label (toward (letter W f).along t) :=
  (tile_reads W f.1).at (letter_at W f) t

lemma letter_start (f : Slice W) : tile W f.1 (ray (W.get f.1).length f.2 1) =
    edge W (letter W f).label (if (letter W f).along then 0 else 1) := by
  have h := letter_read W f 0
  rw [Words.side,show ((f.2.val:ℝ)+(0:I).val) = f.2.val from add_zero _,← ray_one] at h
  rw [h]
  cases (letter W f).along
  · exact congrArg _ unitInterval.symm_zero
  · rfl

lemma letter_stop (f : Slice W) : tile W f.1 (ray (W.get f.1).length (f.2+1) 1) =
    edge W (letter W f).label (if (letter W f).along then 1 else 0) := by
  have h := letter_read W f 1
  rw [Words.side,show ((f.2.val:ℝ)+(1:I).val) = f.2.val+1 from rfl,← ray_one] at h
  rw [h]
  cases (letter W f).along
  · exact congrArg _ unitInterval.symm_one
  · rfl

/-- The triangles of the fans: corners are points of the pasted space, sides are the letters of
the words and the spokes. -/
def fan : Incidences (Pasted W) (ℕ ⊕ Slice W) (Slice W) where
  tip
    | .inl c,b => edge W c (if b then 1 else 0)
    | .inr f,b => tile W f.1 (ray (W.get f.1).length f.2 (if b then 0 else 1))
  side f := ![.inr (follow W f),.inr f,.inl (letter W f).label]
  corner f := ![tile W f.1 (ray (W.get f.1).length f.2 1),
    tile W f.1 (ray (W.get f.1).length (f.2+1) 1),tile W f.1 (ray (W.get f.1).length f.2 0)]
  cornerAt f := ![fun b => if b then 2 else 1,fun b => if b then 2 else 0,
    fun b => if b = (letter W f).along then 1 else 0]
  tipMatchesCorner f i b := by
    have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases all i with rfl | rfl | rfl
    · cases b
      · exact congrArg (tile W f.1) (ray_next f.2.isLt 1).symm
      · exact congrArg (tile W f.1) (ray_zero _ _ _)
    · cases b <;> rfl
    · have start := letter_start W f
      have stop := letter_stop W f
      change edge W (letter W f).label (if b then 1 else 0) =
        ![_,_,_] (if b = (letter W f).along then 1 else 0)
      cases h : (letter W f).along <;> rw [h] at start stop <;> cases b
      · exact stop.symm
      · exact start.symm
      · exact start.symm
      · exact stop.symm
  distinct f i := by
    have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases all i with rfl | rfl | rfl
    · simp
    · simp
    · cases h : (letter W f).along <;> simp [h]
  opposite f i b := by
    have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases all i with rfl | rfl | rfl
    · cases b <;> simp
    · cases b <;> simp
    · by_cases h : b = (letter W f).along <;> simp [h]

/-- Figure 4.35: joining a new center of every polygon to its corners divides the polygons into
triangles, one for each side, and the triangles glue to the same space. Triangle `i` consists of
the points between the spokes to corners `i` and `i+1`. -/
theorem figure_4_35 (ne : ∀ j, W.get j ≠ []) : ∃ e : Realized (fan W) ≃ₜ Pasted W, ∀ f a,
    e (point _ f a) = tile W f.1 (sector (W.get f.1).length f.2 a) := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  let q : (Σ _ : Slice W, Tri) → Fin W.length × D :=
    fun x => (x.1.1,sector (W.get x.1.1).length x.1.2 x.2)
  suffices key : ∃ e : Realized (fan W) ≃ₜ Pasted W, ∀ x, e (Quot.mk _ x) = Quot.mk _ (q x) by
    obtain ⟨e,he⟩ := key
    exact ⟨e,fun f a => he ⟨f,a⟩⟩
  have qc : Continuous q := continuous_sigma fun f => (continuous_const (y := f.1)).prodMk
    (sector_cont (W.get f.1).length f.2)
  have qs : Surjective q := by
    rintro ⟨j,z⟩
    have n : 0 < (W.get j).length := List.length_pos_iff.mpr (ne j)
    obtain ⟨i,hi,a,rfl⟩ := sector_onto n z
    exact ⟨⟨⟨j,i,hi⟩,a⟩,rfl⟩
  let value : ℕ ⊕ Slice W → I → Pasted W := Sum.elim (edge W)
    fun f t => tile W f.1 (ray (W.get f.1).length f.2 (unitInterval.symm t))
  have reads (f i t) : Quot.mk (pairing W) (q ⟨f,along (fan W) f i t⟩) = value ((fan W).side f i) t := by
    change tile W f.1 (sector _ _ _) = _
    rcases all i with rfl | rfl | rfl
    · refine congrArg (tile W f.1) ((sector_right _ _ (r := unitInterval.symm t) ?_ ?_).trans
        (ray_next f.2.isLt _)) <;> simp [along,Bary.span,fan]
    · refine congrArg (tile W f.1) (sector_left _ _ (r := unitInterval.symm t) ?_ ?_) <;>
        simp [along,Bary.span,fan]
    · have h : along (fan W) f 2 t = Bary.span 0 1 (toward (letter W f).along t) := by
        cases h : (letter W f).along <;> refine tri_ext ?_ ?_ ?_ <;>
          simp [along,Bary.span,fan,h,toward]
      rw [h,sector_rim,letter_read,toward_twice]
      rfl
  have tips (f i) : Quot.mk (pairing W) (q ⟨f,vert i⟩) = (fan W).corner f i := by
    change tile W f.1 (sector _ _ _) = _
    rcases all i with rfl | rfl | rfl
    · exact congrArg (tile W f.1) (sector_left _ _ (by simp [vert]) (by simp [vert]))
    · exact congrArg (tile W f.1) (sector_right _ _ (by simp [vert]) (by simp [vert]))
    · exact congrArg (tile W f.1) (sector_left _ _ (by simp [vert]) (by simp [vert]))
  have spoke {f g : Slice W} (h : follow W f = g) {a b : Tri} (ha : a.val 0 = 0)
      (hb : b.val 1 = 0) (e : a.val 2 = b.val 2) :
      point (fan W) f a = point (fan W) g b := by
    have sa := a.property.2
    have sb := b.property.2
    rw [Fin.sum_univ_three] at sa sb
    have a1 := a.property.1 1
    have g' := Quot.sound (Glued.side (K := fan W) (f := f) (i := 0) (g := g) (j := 1)
      (congrArg Sum.inr h) ⟨a.val 2,a.property.1 2,by linarith⟩)
    have x : along (fan W) f 0 ⟨a.val 2,a.property.1 2,by linarith⟩ = a := by
      refine tri_ext ?_ ?_ ?_ <;> simp [along,Bary.span,fan] <;> linarith
    have y : along (fan W) g 1 ⟨a.val 2,a.property.1 2,by linarith⟩ = b := by
      refine tri_ext ?_ ?_ ?_ <;> simp [along,Bary.span,fan] <;> linarith
    rwa [x,y] at g'
  refine compare q (.of_surjective_continuous qs qc) ?_ ?_ ?_
  · rintro _ _ (@⟨f,i,g,j,h,t⟩ | @⟨f,i,g,j,h⟩)
    · rw [reads,reads,h]
    · rw [tips,tips,h]
  · rintro ⟨⟨j,i⟩,a⟩ ⟨⟨k,l⟩,b⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    change j = k at h1
    subst h1
    obtain ⟨e,o⟩ := sector_same i.isLt l.isLt h2
    rcases o with o | ⟨o,rfl⟩ | ⟨x,y,o⟩ | ⟨x,y,o⟩
    · have top {c : Tri} (h : c.val 2 = 1) : c = vert 2 := by
        have s := c.property.2
        have := c.property.1 0; have := c.property.1 1
        rw [Fin.sum_univ_three] at s
        refine tri_ext ?_ ?_ ?_ <;> simp [vert] <;> linarith
      obtain rfl := top o
      obtain rfl := top (e.symm.trans o)
      exact Quot.sound (.corner (congrArg (tile W j) (ray_zero _ _ _)))
    · obtain rfl : i = l := Fin.ext o
      rfl
    · exact spoke (congrArg (Sigma.mk j) (Fin.ext o)) x y e
    · exact (spoke (congrArg (Sigma.mk j) (Fin.ext o)) y x e.symm).symm
  · rintro ⟨j,z⟩ ⟨k,w⟩ ⟨c,t,⟨i,b,hi,hz⟩,⟨l,d,hl,hw⟩⟩
    have lift {j : Fin W.length} {z : D} {i b} (hi : (W.get j)[i]? = some ⟨c,b⟩)
        (hz : z = Words.side (W.get j).length i (toward b t)) : ∃ f : Slice W,
        (fan W).side f 2 = .inl c ∧ q ⟨f,along (fan W) f 2 t⟩ = (j,z) := by
      obtain ⟨n,hn⟩ := List.getElem?_eq_some_iff.mp hi
      refine ⟨⟨j,i,n⟩,congrArg (fun m : Mark => Sum.inl m.label) hn,?_⟩
      have hb : (letter W ⟨j,i,n⟩).along = b := congrArg Mark.along hn
      have h : along (fan W) ⟨j,i,n⟩ 2 t = Bary.span 0 1 (toward b t) := by
        subst hb
        cases h : (letter W ⟨j,i,n⟩).along <;> refine tri_ext ?_ ?_ ?_ <;>
          simp [along,Bary.span,fan,h,toward]
      change (j,sector _ _ _) = _
      rw [h,sector_rim,hz]
    obtain ⟨f,hf,ef⟩ := lift hi hz
    obtain ⟨g,hg,eg⟩ := lift hl hw
    exact ⟨_,_,ef,eg,Quot.sound (.side (hf.trans hg.symm) t)⟩

end Pattern

abbrev PolygonsDividedFromCenters := @figure_4_35

/-- Every space pasted from polygons has a finite triangulation. -/
theorem pasted_triangulated {W : List Word} (hp : W ≠ []) (ne : ∀ w ∈ W, w ≠ []) :
    definition_4_9 (Pasted W) := by
  have n : 0 < W.length := List.length_pos_iff.mpr hp
  have m (j) : W.get j ≠ [] := ne _ (List.get_mem W j)
  have : Nonempty (Pasted W) := ⟨tile W ⟨0,n⟩ (Chapter01.rim 1)⟩
  have : Nonempty (Slice W) := ⟨⟨⟨0,n⟩,0,List.length_pos_iff.mpr (m _)⟩⟩
  obtain ⟨e,_⟩ := figure_4_35 W m
  obtain ⟨a,b,pos,⟨T⟩⟩ := second_subdivision_finite (fan W)
  exact ⟨a,b,pos,⟨T.rename (.refl _) (.refl _) e⟩⟩
end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
