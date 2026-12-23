import Lebl.BasicAnalysis2.Chapter09.Paths

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Metric Chapter08
open scoped Topology
variable {n : ℕ} {γ : ℝ → E n} {a b c : ℝ} {V A B : Set (E n)}

/-- A finite sequence with ends A and B and union D of the intervening balls.
A link has just two intersecting ends. Splicing at one shared ball C requires
every set before C to be disjoint from every set after C. -/
inductive BallChain (V : Set (E n)) : Set (E n) → Set (E n) → Set (E n) → Prop
  | link {A B : Set (E n)} : (A ∩ B).Nonempty → BallChain V A ∅ B
  | splice {A L R B : Set (E n)} {x : E n} {r : ℝ} :
      0 < r → ball x r ⊆ V →
      BallChain V A L (ball x r) → BallChain V (ball x r) R B →
      Disjoint (A ∪ L) (R ∪ B) → BallChain V A (L ∪ ball x r ∪ R) B

namespace BallChain

/-- Leave the end radii free so the two chains at a corner can share a ball.
The open set W only needs to contain the open subarc. -/
private def CanCover (γ : ℝ → E n) (V : Set (E n)) (a b : ℝ) :=
  ∀ W, IsOpen W → MapsTo γ (Ioo a b) W →
    ∃ ε > (0 : ℝ), ∀ r s : ℝ, 0 < r → r < ε → 0 < s → s < ε →
      ∃ D, BallChain V (ball (γ a) r) D (ball (γ b) s) ∧ D ⊆ W ∧
        MapsTo γ (Icc a b) (ball (γ a) r ∪ D ∪ ball (γ b) s)

private theorem join (ab : a < b) (bc : b < c) (cont : ContinuousOn γ (Icc a c))
    (inj : InjOn γ (Icc a c)) (ambient : γ b ∈ V) (op : IsOpen V)
    (left : CanCover γ V a b) (right : CanCover γ V b c) : CanCover γ V a c := by
  intro W openW inside
  let S := γ '' Icc a b
  let T := γ '' Icc b c
  have closedS : IsClosed S :=
    (isCompact_Icc.image_of_continuousOn (cont.mono (Icc_subset_Icc le_rfl bc.le))).isClosed
  have closedT : IsClosed T :=
    (isCompact_Icc.image_of_continuousOn (cont.mono (Icc_subset_Icc ab.le le_rfl))).isClosed
  let U := {x | infDist x S < infDist x T}
  let Z := {x | infDist x T < infDist x S}
  have openU : IsOpen U := isOpen_lt (continuous_infDist_pt S) (continuous_infDist_pt T)
  have openZ : IsOpen Z := isOpen_lt (continuous_infDist_pt T) (continuous_infDist_pt S)
  have inU (t) (l : a ≤ t) (h : t < b) : γ t ∈ U := by
    change infDist (γ t) S < infDist (γ t) T
    rw [infDist_zero_of_mem (show γ t ∈ S from ⟨t,⟨l,h.le⟩,rfl⟩)]
    apply (closedT.notMem_iff_infDist_pos ⟨γ b,b,left_mem_Icc.mpr bc.le,rfl⟩).mp
    rintro ⟨u,hu,e⟩
    exact h.not_ge ((inj ⟨ab.le.trans hu.1,hu.2⟩ ⟨l,(h.trans bc).le⟩ e) ▸ hu.1)
  have inZ (t) (h : b < t) (r : t ≤ c) : γ t ∈ Z := by
    change infDist (γ t) T < infDist (γ t) S
    rw [infDist_zero_of_mem (show γ t ∈ T from ⟨t,⟨h.le,r⟩,rfl⟩)]
    apply (closedS.notMem_iff_infDist_pos ⟨γ b,b,right_mem_Icc.mpr ab.le,rfl⟩).mp
    rintro ⟨u,hu,e⟩
    exact h.not_ge ((inj ⟨hu.1,hu.2.trans bc.le⟩ ⟨(ab.trans h).le,r⟩ e) ▸ hu.2)
  obtain ⟨p,hp,P⟩ := left (W ∩ U) (openW.inter openU) fun t ht =>
    ⟨inside ⟨ht.1,ht.2.trans bc⟩,inU t ht.1.le ht.2⟩
  obtain ⟨q,hq,Q⟩ := right (W ∩ Z) (openW.inter openZ) fun t ht =>
    ⟨inside ⟨ab.trans ht.1,ht.2⟩,inZ t ht.1 ht.2.le⟩
  obtain ⟨u,hu,subU⟩ := Metric.isOpen_iff.mp openU _ (inU a le_rfl ab)
  obtain ⟨z,hz,subZ⟩ := Metric.isOpen_iff.mp openZ _ (inZ c bc le_rfl)
  obtain ⟨d,hd,subD⟩ := Metric.isOpen_iff.mp (openW.inter op) (γ b) ⟨inside ⟨ab,bc⟩,ambient⟩
  let m := min d (min p q) / 2
  have hm : 0 < m := by unfold m; positivity
  have small : m < min d (min p q) := half_lt_self (by positivity)
  obtain ⟨md,mp,mq⟩ := (show m < d ∧ m < p ∧ m < q by simpa only [lt_min_iff] using small)
  have mid := (ball_subset_ball md.le).trans subD
  refine ⟨min (min p u) (min q z),by positivity,?_⟩
  intro r s hr rp hs sq
  simp only [lt_min_iff] at rp sq
  obtain ⟨L,cl,sl,ml⟩ := P r m hr rp.1.1 hm mp
  obtain ⟨R,cr,sr,mr⟩ := Q m s hm mq hs sq.2.1
  have sep : Disjoint U Z := disjoint_left.mpr fun x h k =>
    lt_asymm (show infDist x S < infDist x T from h) k
  refine ⟨_,.splice hm (mid.trans inter_subset_right) cl cr (sep.mono
    (union_subset ((ball_subset_ball rp.1.2.le).trans subU) (sl.trans inter_subset_right))
    (union_subset (sr.trans inter_subset_right) ((ball_subset_ball sq.2.2.le).trans subZ))),
    union_subset (union_subset (sl.trans inter_subset_left) (mid.trans inter_subset_left))
      (sr.trans inter_subset_left),?_⟩
  intro t ht
  rcases le_total t b with h|h
  · rcases ml ⟨ht.1,h⟩ with ((e|e)|e)
    · exact .inl (.inl e)
    · exact .inl (.inr (.inl (.inl e)))
    · exact .inl (.inr (.inl (.inr e)))
  rcases mr ⟨h,ht.2⟩ with ((e|e)|e)
  · exact .inl (.inr (.inl (.inr e)))
  · exact .inl (.inr (.inr e))
  · exact .inr e


-- Insert the mesh balls one at a time, keeping the next ball available for gluing.
private theorem mesh {u w h ρ : ℝ} (step : 0 < h) (pos : 0 < ρ)
    (N : ℕ) (size : w = u + N*h)
    (fits : ∀ t ∈ Icc u w, ball (γ t) ρ ⊆ V)
    (apart : ∀ x ∈ Icc u w, ∀ y ∈ Icc u w, x + 2*h ≤ y →
      Disjoint (ball (γ x) ρ) (ball (γ y) ρ))
    (near : ∀ x ∈ Icc u w, ∀ t ∈ Icc u w, |t-x| ≤ h/2 → γ t ∈ ball (γ x) ρ)
    (first : (A ∩ ball (γ u) ρ).Nonempty) (last : (ball (γ w) ρ ∩ B).Nonempty)
    (ends : Disjoint A B)
    (skipA : ∀ t ∈ Icc u w, u+h ≤ t → Disjoint A (ball (γ t) ρ))
    (skipB : ∀ t ∈ Icc u w, t+h ≤ w → Disjoint (ball (γ t) ρ) B) :
    ∃ D, BallChain V A D B ∧ MapsTo γ (Icc u w) D ∧ ball (γ u) ρ ⊆ D ∧
      ∀ x ∈ D, ∃ t ∈ Icc u w, x ∈ ball (γ t) ρ := by
  induction N generalizing u A with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at size
    subst w
    have hu : u ∈ Icc u u := ⟨le_rfl,le_rfl⟩
    refine ⟨_,.splice pos (fits u hu) (.link first) (.link last) (by simpa using ends),?_⟩
    simp only [empty_union,union_empty]
    refine ⟨?_,Subset.rfl,fun x hx => ⟨u,hu,hx⟩⟩
    intro t ht
    rw [show t = u from le_antisymm ht.2 ht.1]
    exact mem_ball_self pos
  | succ N ih =>
    push_cast at size
    have next : w = u+h+N*h := by linarith
    have le : u+h ≤ w := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) step.le]
    have hu : u ∈ Icc u w := ⟨le_rfl,by linarith⟩
    have hv : u+h ∈ Icc u w := ⟨by linarith,le⟩
    have sub := Icc_subset_Icc hv.1 (le_refl w)
    have mid : u+h/2 ∈ Icc u w := ⟨by linarith,by linarith⟩
    obtain ⟨R,chain,cover,head,loc⟩ := ih (A := ball (γ u) ρ) next
      (fun t ht => fits t (sub ht))
      (fun x hx y hy => apart x (sub hx) y (sub hy))
      (fun x hx t ht => near x (sub hx) t (sub ht))
      ⟨_,near u hu _ mid (by rw [abs_le]; constructor <;> linarith),
        near _ hv _ mid (by rw [abs_le]; constructor <;> linarith)⟩
      (skipB u hu le)
      (fun t ht h' => apart u hu t (sub ht) (by linarith))
      (fun t ht => skipB t (sub ht))
    have sep : Disjoint A R := by
      refine disjoint_left.mpr fun x ax rx => ?_
      obtain ⟨t,ht,hx⟩ := loc x rx
      exact disjoint_left.mp (skipA t (sub ht) ht.1) ax hx
    refine ⟨_,.splice pos (fits u hu) (.link first) chain
      (by rw [union_empty]; exact disjoint_union_right.mpr ⟨sep,ends⟩),?_⟩
    rw [empty_union]
    refine ⟨?_,subset_union_left,?_⟩
    · intro t ht
      by_cases small : t ≤ u+h/2
      · exact .inl (near u hu t ht (by rw [abs_le]; constructor <;> linarith [ht.1]))
      by_cases big : u+h ≤ t
      · exact .inr (cover ⟨big,ht.2⟩)
      exact .inr (head (near _ hv t ht (by rw [abs_le]; constructor <;> linarith)))
    rintro x (hx|hx)
    · exact ⟨u,hu,hx⟩
    obtain ⟨t,ht,hit⟩ := loc x hx
    exact ⟨t,sub ht,hit⟩


-- Two successive displacements X and Y are close to p • v and q • v.
-- Compare p • (X + Y) with (p + q) • X to bound the radial gain.
private theorem gain {X Y v : E n} {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (speed : ‖v‖ = 10*d) (hx : ‖X - p • v‖ ≤ d*p) (hy : ‖Y - q • v‖ ≤ d*q) :
    ‖X‖ + 7*d*q ≤ ‖X+Y‖ := by
  have lower (Z : E n) (r : ℝ) (hr : 0 ≤ r) (e : ‖Z - r • v‖ ≤ d*r) :
      9*d*r ≤ ‖Z‖ := by
    have h := norm_sub_norm_le (r • v) Z
    rw [norm_sub_rev, norm_smul,Real.norm_of_nonneg hr,speed] at h
    linarith
  rcases hp.eq_or_lt with eq|lt
  · subst p
    simp only [zero_smul,sub_zero,mul_zero] at hx
    rw [norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)),norm_zero,zero_add,zero_add]
    linarith [lower Y q hq hy,norm_nonneg Y]
  have h := norm_sub_norm_le ((p+q) • X) (p • (X+Y))
  rw [show (p+q) • X - p • (X+Y) = q • (X-p • v) - p • (Y-q • v) by module] at h
  have e := h.trans (norm_sub_le _ _)
  simp only [norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg hq,
    Real.norm_of_nonneg (add_nonneg hp hq)] at e
  apply le_of_mul_le_mul_left _ lt
  linarith [mul_le_mul_of_nonneg_left hx hq,mul_le_mul_of_nonneg_left hy hp,
    mul_le_mul_of_nonneg_left (lower X p hp hx) hq]

private def Straight (γ : ℝ → E n) (a b d : ℝ) :=
  (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (γ x) (γ y) ≤ 11*d*|x-y|) ∧
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, x ≤ y → y ≤ z →
    dist (γ x) (γ y) + 7*d*(z-y) ≤ dist (γ x) (γ z) ∧
    dist (γ y) (γ z) + 7*d*(y-x) ≤ dist (γ x) (γ z)

private theorem straight {v : ℝ → E n} {w : E n} {d : ℝ} (speed : ‖w‖ = 10*d)
    (der : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (close : ∀ t ∈ Icc a b, ‖v t - w‖ ≤ d) : Straight γ a b d := by
  have bound (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) :
      ‖γ y - γ x - (y-x) • w‖ ≤ d*|y-x| := by
    have diff (t) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (fun s => γ s - s • w) (v t - w) (Icc a b) t := by
      simpa only [one_smul,Pi.sub_def,id_eq] using
        (der t ht).sub ((hasDerivWithinAt_id t (Icc a b)).smul_const w)
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le diff close hx hy
    rw [Real.norm_eq_abs] at h
    rw [sub_smul,show γ y - γ x - (y • w - x • w) = γ y - y • w - (γ x - x • w) by abel]
    exact h
  constructor
  · intro x hx y hy
    rw [dist_eq_norm_sub]
    have h := norm_sub_norm_le (γ x - γ y) ((x-y) • w)
    rw [norm_smul,Real.norm_eq_abs,speed] at h
    linarith [bound y hy x hx]
  intro x hx y hy z hz xy yz
  have one := bound x hx y hy
  have two := bound y hy z hz
  rw [abs_of_nonneg (sub_nonneg.mpr xy)] at one
  rw [abs_of_nonneg (sub_nonneg.mpr yz)] at two
  have l := gain (sub_nonneg.mpr xy) (sub_nonneg.mpr yz) speed one two
  have r := gain (sub_nonneg.mpr yz) (sub_nonneg.mpr xy) speed two one
  rw [show γ y - γ x + (γ z - γ y) = γ z - γ x by abel] at l
  rw [show γ z - γ y + (γ y - γ x) = γ z - γ x by abel] at r
  simp only [dist_eq_norm_sub']
  exact ⟨l,r⟩


private theorem overlap {x y : E n} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : dist x y < r+s) : (ball x r ∩ ball y s).Nonempty := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (mt (disjoint_ball_ball_iff hr hs).mp h.not_ge)
  exact ⟨z,hz,hz'⟩

private theorem shortPiece {d : ℝ} (hd : 0 < d) (ab : a < b)
    (cont : ContinuousOn γ (Icc a b)) (inj : InjOn γ (Icc a b))
    (op : IsOpen V) (ambient : MapsTo γ (Icc a b) V)
    (line : Straight γ a b d) : CanCover γ V a b := by
  intro W openW inside
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have gap := dist_pos.mpr (show γ a ≠ γ b from fun e => ab.ne (inj ha hb e))
  refine ⟨dist (γ a) (γ b) / 3,by positivity,?_⟩
  intro r s hr smallR hs smallS
  -- Start and finish the mesh on the two end spheres.
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc ab.le
    (show ContinuousOn (fun t => dist (γ a) (γ t)) (Icc a b) from
      by simp only [dist_eq_norm_sub]; exact (continuousOn_const.sub cont).norm) (show r ∈ Icc _ _ from ⟨by simpa using hr.le,by linarith⟩)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc' ab.le
    (show ContinuousOn (fun t => dist (γ t) (γ b)) (Icc a b) from
      by simp only [dist_eq_norm_sub]; exact (cont.sub continuousOn_const).norm) (show s ∈ Icc _ _ from ⟨by simpa using hs.le,by linarith⟩)
  change dist (γ a) (γ u) = r at eu
  change dist (γ w) (γ b) = s at ew
  have au : a < u := hu.1.lt_of_ne fun e => by rw [← e,dist_self] at eu; linarith
  have wb : w < b := hw.2.lt_of_ne fun e => by rw [e,dist_self] at ew; linarith
  have uw : u < w := by
    by_contra! h
    linarith [(line.2 a ha w hw u hu hw.1 h).1,dist_triangle (γ a) (γ w) (γ b),
      mul_nonneg hd.le (sub_nonneg.mpr h)]
  have sub := Icc_subset_Icc hu.1 hw.2
  obtain ⟨δ,hδ,room⟩ := (isCompact_Icc.image_of_continuousOn (cont.mono sub)
    ).exists_thickening_subset_open (openW.inter op) (by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨inside ⟨au.trans_le ht.1,ht.2.trans_lt wb⟩,ambient (sub ht)⟩)
  -- The radius 6dh lies between half the upper displacement bound (11dh)
  -- and the lower radial gain (7dh) in one time step h.
  obtain ⟨N,hN⟩ := exists_nat_gt (6*d*(w-u)/δ)
  have span := sub_pos.mpr uw
  have positive : 0 < (N : ℝ) := lt_trans (by positivity) hN
  let h := (w-u)/N
  let ρ := 6*d*h
  have step : 0 < h := by unfold h; positivity
  have pos : 0 < ρ := by unfold ρ; positivity
  have size : w = u+N*h := by unfold h; rw [mul_div_cancel₀ _ positive.ne']; ring
  have small : ρ < δ := by
    unfold ρ h
    rw [← mul_div_assoc,div_lt_iff₀ positive]
    linarith [(div_lt_iff₀ hδ).mp hN]
  have fits (t) (ht : t ∈ Icc u w) : ball (γ t) ρ ⊆ W ∩ V :=
    (ball_subset_ball small.le).trans
      ((ball_subset_thickening (mem_image_of_mem γ ht) δ).trans room)
  have apart (x) (hx : x ∈ Icc u w) (y) (hy : y ∈ Icc u w) (far : x+2*h ≤ y) :
      Disjoint (ball (γ x) ρ) (ball (γ y) ρ) := by
    have l := (line.2 x (sub hx) x (sub hx) y (sub hy) le_rfl (by linarith)).1
    rw [dist_self] at l
    apply ball_disjoint_ball
    unfold ρ
    linarith [mul_le_mul_of_nonneg_left far hd.le,mul_pos hd step]
  have near (x) (hx : x ∈ Icc u w) (t) (ht : t ∈ Icc u w) (half : |t-x| ≤ h/2) :
      γ t ∈ ball (γ x) ρ := by
    apply mem_ball.mpr
    unfold ρ
    linarith [line.1 t (sub ht) x (sub hx),mul_le_mul_of_nonneg_left half hd.le,mul_pos hd step]
  obtain ⟨D,chain,cover,_,loc⟩ := mesh step pos N size
    (fun t ht => (fits t ht).trans inter_subset_right) apart near
    (overlap hr pos (by linarith : dist (γ a) (γ u) < r+ρ))
    (overlap pos hs (by linarith : dist (γ w) (γ b) < ρ+s))
    (ball_disjoint_ball (by linarith)) (by
      intro t ht far
      apply ball_disjoint_ball
      unfold ρ
      linarith [(line.2 a ha u hu t (sub ht) hu.1 ht.1).1,
        mul_le_mul_of_nonneg_left far hd.le,mul_pos hd step]) (by
      intro t ht far
      apply ball_disjoint_ball
      unfold ρ
      linarith [(line.2 t (sub ht) w hw b hb ht.2 hw.2).2,
        mul_le_mul_of_nonneg_left far hd.le,mul_pos hd step])
  refine ⟨D,chain,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,e⟩ := loc x hx
    exact (fits t ht e).1
  intro t ht
  rcases lt_or_ge t u with l|l
  · left; left
    rw [mem_ball,dist_comm]
    linarith [(line.2 a ha t ht u hu ht.1 l.le).1,mul_pos hd (sub_pos.mpr l)]
  rcases lt_or_ge w t with g|g
  · right
    rw [mem_ball]
    linarith [(line.2 w hw t ht b hb g.le ht.2).2,mul_pos hd (sub_pos.mpr g)]
  exact .inl (.inr (cover ⟨l,g⟩))


private theorem regularCover (reg : Regular γ a b) (inj : InjOn γ (Icc a b))
    (op : IsOpen V) (ambient : MapsTo γ (Icc a b) V) : CanCover γ V a b := by
  have cont := exercise_9_2_1 reg.pieces
  obtain ⟨ab,v,⟨der,cv⟩,nonzero⟩ := reg
  let W (t : Icc a b) := (Icc a b).restrict v ⁻¹' ball (v t) (‖v t‖/10)
  obtain ⟨u,start,mono,⟨N,finish⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_Icc ab.le
    (c := W) (fun _ => isOpen_ball.preimage cv.restrict)
    (fun t _ => mem_iUnion.mpr ⟨t,mem_ball_self (div_pos
      (norm_pos_iff.mpr (nonzero _ t.property)) (by norm_num))⟩)
  have build (i : ℕ) : a < u i → CanCover γ V a (u i) := by
    induction i with
    | zero => rw [start]; exact fun h => (lt_irrefl _ h).elim
    | succ i ih =>
      intro pos
      rcases (mono (Nat.le_succ i)).eq_or_lt with eq|lt
      · rw [← eq] at pos ⊢
        exact ih pos
      obtain ⟨t,hit⟩ := sub i
      have incl := Icc_subset_Icc (u i).property.1 (u (i+1)).property.2
      have piece : CanCover γ V (u i) (u (i+1)) := by
        refine shortPiece (div_pos (norm_pos_iff.mpr (nonzero _ t.property))
          (by norm_num : (0 : ℝ) < 10)) lt (cont.mono incl) (inj.mono incl) op
          (ambient.mono_left incl) (straight (w := v t) (v := v) (by ring)
            (fun x hx => (der x (incl hx)).mono incl) ?_)
        intro x hx
        exact (mem_ball_iff_norm.mp (hit (show (⟨x,incl hx⟩ : Icc a b) ∈
          Icc (u i) (u (i+1)) from hx))).le
      rcases (u i).property.1.eq_or_lt with eq|l
      · rwa [← eq] at piece
      have inc := Icc_subset_Icc (le_refl a) (u (i+1)).property.2
      exact join l lt (cont.mono inc) (inj.mono inc) (ambient (u i).property) op (ih l) piece
  simpa only [finish N le_rfl,ab, true_implies] using build N

private theorem cover (k : Pieces γ a b) (inj : InjOn γ (Icc a b))
    (op : IsOpen V) (ambient : MapsTo γ (Icc a b) V) : CanCover γ V a b := by
  refine k.induct (P := CanCover γ V) ?_ ?_
  · intro x y z l xy yz r left right
    have sub := Icc_subset_Icc l r
    exact join xy yz ((exercise_9_2_1 k).mono sub) (inj.mono sub)
      (ambient ⟨l.trans xy.le,yz.le.trans r⟩) op left right
  intro x y l r reg
  have sub := Icc_subset_Icc l r
  exact regularCover reg (inj.mono sub) op (ambient.mono_left sub)

end BallChain

/-- Exercise 9.3.7, Hint 2 (supplied proof). All balls lie in the prescribed
open set, so the local potential theorem applies on each of them. -/
theorem p089_l28 (op : IsOpen V) (k : Pieces γ a b) (inj : InjOn γ (Icc a b))
    (ambient : MapsTo γ (Icc a b) V) :
    ∃ r > 0, ∃ D, ball (γ a) r ⊆ V ∧ ball (γ b) r ⊆ V ∧
      BallChain V (ball (γ a) r) D (ball (γ b) r) ∧
      Trace γ a b ⊆ ball (γ a) r ∪ D ∪ ball (γ b) r := by
  obtain ⟨ε,hε,build⟩ := BallChain.cover k inj op ambient V op (ambient.mono_left Ioo_subset_Icc_self)
  obtain ⟨p,hp,left⟩ := Metric.isOpen_iff.mp op _ (ambient (left_mem_Icc.mpr k.1.le))
  obtain ⟨q,hq,right⟩ := Metric.isOpen_iff.mp op _ (ambient (right_mem_Icc.mpr k.1.le))
  let r := min ε (min p q) / 2
  have pos : 0 < r := by unfold r; positivity
  have small : r < min ε (min p q) := half_lt_self (by positivity)
  simp only [lt_min_iff] at small
  obtain ⟨D,chain,_,cover⟩ := build r r pos small.1 pos small.1
  exact ⟨r,pos,D,(ball_subset_ball small.2.1.le).trans left,
    (ball_subset_ball small.2.2.le).trans right,chain,mapsTo_iff_image_subset.mp cover⟩
abbrev OrderedBallCover := @p089_l28 -- 89:28-29 Splice short chains at shared balls along the arc.

end Lebl.BasicAnalysis2.Chapter09
