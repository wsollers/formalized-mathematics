import Kinsey.TopologyOfSurfaces.Chapter11.Surgery

/-! Figures 11.23 to 11.25 (pp. 238–240, PDF 244–246): surgery on the torus and
on the Klein bottle. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter04 Chapter05 Chapter10 Counting Metric Set Real
open scoped ContDiff
noncomputable section

variable {N : ℕ} {M : Set (Point N)}

/-- The plane rolled up onto `M` as a torus: the identifications are those of the
square with both pairs of opposite sides pasted straight. -/
structure RolledTorus (q : Point 2 → M) : Prop where
  immersed : Immersed q
  onto : Function.Surjective q
  same : ∀ x y : Point 2, q x = q y ↔ ∃ k l : ℤ, y 0 = x 0+k ∧ y 1 = x 1+l

/-- The plane rolled up onto `M` as a Klein bottle: an odd number of steps along
the first axis turns the second axis over. -/
structure RolledKlein (q : Point 2 → M) : Prop where
  immersed : Immersed q
  onto : Function.Surjective q
  same : ∀ x y : Point 2, q x = q y ↔
    (∃ k l : ℤ, y 0 = x 0+2*k ∧ y 1 = x 1+l) ∨ ∃ k l : ℤ, y 0 = x 0+2*k+1 ∧ y 1 = -x 1+l

private lemma small {a b : ℝ} {k : ℤ} (h : b = a+k) (s : |b-a| < 1) : k = 0 := by
  rw [h,add_sub_cancel_left] at s
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast s)

lemma RolledTorus.seamed {q : Point 2 → M} (Q : RolledTorus q) : Seamed 1 q where
  sign := .inl rfl
  immersed := Q.immersed
  onto := Q.onto
  turn x y a := fun ⟨l,b⟩ => (Q.same x y).mpr ⟨0,l,by rw [a]; simp,b⟩
  pass y := ((Q.same y _).mpr ⟨1,0,by change y 0+1 = _; simp,by
    change 1*y 1+0 = _; simp⟩).symm
  apart x y e s := by
    obtain ⟨k,l,a,b⟩ := (Q.same x y).mp e
    rw [small a s] at a
    exact ⟨by simpa using a.symm,l,b⟩

lemma RolledKlein.seamed {q : Point 2 → M} (Q : RolledKlein q) : Seamed (-1) q where
  sign := .inr rfl
  immersed := Q.immersed
  onto := Q.onto
  turn x y a := fun ⟨l,b⟩ => (Q.same x y).mpr (.inl ⟨0,l,by rw [a]; simp,b⟩)
  pass y := ((Q.same y _).mpr (.inr ⟨0,0,by change y 0+1 = _; simp,by
    change -1*y 1+0 = _; simp⟩)).symm
  apart x y e s := by
    rcases (Q.same x y).mp e with ⟨k,l,a,b⟩ | ⟨k,l,a,b⟩
    · have := small (k := 2*k) (by rw [a]; push_cast; ring) s
      have z : k = 0 := by omega
      rw [z] at a
      exact ⟨by simpa using a.symm,l,b⟩
    · have := small (k := 2*k+1) (by rw [a]; push_cast; ring) s
      omega

/-- Surgery on `M` along the meridian `q (0,t)`, for the field `v`.

`v` has no zero on the meridian. Cutting along it leaves a cylinder, here the part
`band` of the sphere between two heights: `closing q` sews it up to `M` again,
identifying each point of the lower rim with its image under `step` on the upper
rim and nothing else. So the boundary of the cut surface is two copies of the
meridian. The caps below and above are smooth discs, and with them the cut surface
is the whole sphere. The field `w` there is a continuous tangent field, has isolated
zeros, and has the coordinates of `v` on the cylinder. -/
structure HandleSurgery {ε : ℝ} (hε : ε^2 = 1) (q : Point 2 → M) (v : M → Point N)
    (w : UnitTwoSphere → Point 3) : Prop where
  clear : ∀ y : Point 2, y 0 = 0 → v (q y) ≠ 0
  continuous : ContinuousOn (closing q) band
  onto : closing q '' band = univ
  sewn : ∀ x ∈ band, ∀ x' ∈ band, closing q x = closing q x' ↔
    x = x' ∨ (x.val 2 = 0 ∧ x' = step hε x) ∨ (x'.val 2 = 0 ∧ x = step hε x')
  rims : ∀ y : Point 2, y 0 = 0 → roll y ∈ band ∧ step hε (roll y) ∈ band ∧
    closing q (roll y) = q y ∧ closing q (step hε (roll y)) = q y
  lower : ∃ W : Window 2 (sphere (0 : Point 3) 1), W.map '' closedBall 0 2 = {x | x.val 2 ≤ 0}
  upper : ∃ (W : Window 2 (sphere (0 : Point 3) 1)) (r : ℝ), 0 < r ∧
    W.map '' closedBall 0 r = {x | tanh (2*π) ≤ x.val 2}
  field : Surgered q v w

lemma handle_surgery {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) (h : SmoothSubmanifold 2 M)
    {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v) :
    ∃ c : ℝ, ∃ w, HandleSurgery S.sq (fun y => q (y+c•east)) v w := by
  obtain ⟨c,hc⟩ := clear_meridian S h hv hi
  have e : slide q (flip 1) (c•east) = fun y => q (y+c•east) := by
    rw [flip_id]; rfl
  have T := e ▸ S.start c
  have clear (y : Point 2) (y0 : y 0 = 0) : v (q (y+c•east)) ≠ 0 := by
    refine hc _ ?_
    change y 0+c*1 = c
    rw [y0]; ring
  obtain ⟨w,hw⟩ := surgery_field T h hv hi clear
  obtain ⟨a,b,s⟩ := cylinder_closed T
  have k : tanh (2*π) = tanh (2*π*1) := by rw [mul_one]
  refine ⟨c,w,clear,a,b,s,fun y y0 => ?_,caps_disc.1,caps_disc.2,hw⟩
  have t : (flip ε y+east) 0 = 1 := by
    change y 0+1 = 1
    rw [y0,zero_add]
  rw [step_roll S.sq S.sign]
  change _ ∧ roll (flip ε y+east) ∈ band ∧ _ ∧ closing _ (roll (flip ε y+east)) = _
  rw [closing_roll T,closing_roll T,T.pass]
  exact ⟨⟨(roll_low y).mpr y0.ge,(roll_high y).mpr (y0 ▸ zero_le_one)⟩,
    ⟨(roll_low _).mpr (t ▸ zero_le_one),(roll_high _).mpr t.le⟩,rfl,rfl⟩

/-- The count after surgery, for any field on the sphere that it may give. -/
structure IndexBalance {ε : ℝ} (hε : ε^2 = 1) (h : SmoothSubmanifold 2 M) (q : Point 2 → M)
    (v : M → Point N) (w : UnitTwoSphere → Point 3) : Prop where
  /-- The zeros on the cylinder are those of `v`, with their indices; the others lie
  in the caps and add up to two, as they do on the sphere made of the two caps. -/
  count : ∃ (Z : Finset M) (X Y : Finset UnitTwoSphere), (∀ p, p ∈ Z ↔ v p = 0) ∧
    (∀ x, x ∈ X ↔ w x = 0 ∧ x ∈ band) ∧
    (∀ x, x ∈ Y ↔ w x = 0 ∧ (x.val 2 ≤ 0 ∨ tanh (2*π) ≤ x.val 2)) ∧
    BijOn (closing q) X Z ∧ (∀ x ∈ X, site h v (closing q x) = site sphere_smooth w x) ∧
    ∑ p ∈ Z, site h v p + ∑ x ∈ Y, site sphere_smooth w x = 2 ∧
    (∃ u, SewnField hε w u ∧ ∑ x ∈ Y, site sphere_smooth w x = total sphere_smooth u) ∧
    ∑ x ∈ Y, site sphere_smooth w x = 2 ∧ ∑ p ∈ Z, site h v p = 0
  zero : total h v = 0
  euler : ∀ {J : Type} {C : Cells J M} {K : Set J} (hK : CellComplex C K),
    Realization C K = univ → (∀ i ∈ K, C.dim i ≤ 2) → CellEuler C K hK = total h v

lemma index_balance {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) (h : SmoothSubmanifold 2 M)
    {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v)
    {w : UnitTwoSphere → Point 3} (W : HandleSurgery S.sq q v w) :
    IndexBalance S.sq h q v w := by
  have := S.compact
  have k := surgery_count S h hv W.clear W.field
  refine ⟨k,?_,fun hK hR le => (index_sum h hv hi hK hR le).symm⟩
  obtain ⟨Z,X,Y,memZ,-,-,-,-,-,-,-,z⟩ := k
  exact (total_eq h hv fun p e => (memZ p).mpr e).trans z

private lemma moved {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) (c : ℝ) :
    Seamed ε fun y => q (y+c•east) := by
  have e : slide q (flip 1) (c•east) = fun y => q (y+c•east) := by
    rw [flip_id]; rfl
  exact e ▸ S.start c

/-- Figure 11.23 (pp. 238–239, PDF 244–245). On a smooth torus with a field whose
zeros are isolated there is a meridian without zeros; cutting along it and closing
both rims with discs gives a sphere, and the field extends over the discs. -/
theorem figure_11_23 {q : Point 2 → M} (Q : RolledTorus q) (h : SmoothSubmanifold 2 M)
    {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v) :
    ∃ c : ℝ, ∃ w, HandleSurgery (one_pow 2) (fun y => q (y+c•east)) v w :=
  handle_surgery Q.seamed h hv hi
abbrev TorusSurgery := @figure_11_23

/-- Figure 11.24 (pp. 238–239, PDF 244–245). The two discs make a sphere by
themselves, so the new zeros carry index two in all and the old ones carry zero.
This holds for every extension of the field over the discs. -/
theorem figure_11_24 {q : Point 2 → M} (Q : RolledTorus q) (h : SmoothSubmanifold 2 M)
    {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v) (c : ℝ)
    {w : UnitTwoSphere → Point 3}
    (W : HandleSurgery (one_pow 2) (fun y => q (y+c•east)) v w) :
    IndexBalance (one_pow 2) h (fun y => q (y+c•east)) v w :=
  index_balance (moved Q.seamed c) h hv hi W
abbrev DiscsMakeSphere := @figure_11_24

/-- Figure 11.25 (pp. 239–240, PDF 245–246). Surgery on the handle of a smooth
Klein bottle, and the count that follows from it. -/
theorem figure_11_25 {q : Point 2 → M} (Q : RolledKlein q) (h : SmoothSubmanifold 2 M)
    {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v) :
    (∃ c : ℝ, ∃ w, HandleSurgery Q.seamed.sq (fun y => q (y+c•east)) v w) ∧
      ∀ (c : ℝ) (w), HandleSurgery Q.seamed.sq (fun y => q (y+c•east)) v w →
        IndexBalance Q.seamed.sq h (fun y => q (y+c•east)) v w :=
  ⟨handle_surgery Q.seamed h hv hi,fun c _ W => index_balance (moved Q.seamed c) h hv hi W⟩
abbrev KleinSurgery := @figure_11_25

end
end Kinsey.TopologyOfSurfaces.Chapter11
