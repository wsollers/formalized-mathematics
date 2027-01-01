import Kinsey.TopologyOfSurfaces.Chapter10.Parity
import Kinsey.TopologyOfSurfaces.Chapter04.Arcs

/-!
Inside and outside of a simple closed polygon, as the book defines them: count
the crossings of a ray which avoids the vertices. The parity does not depend on
the ray, it is locally constant off the polygon, it is even far away, and it
changes across an edge. With the Jordan curve theorem the two parity classes
are the two components.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Bornology Complex Topology Rays
open scoped Classical
open Chapter03 (Wrap)
noncomputable section

/-- The part of `[0,1]` already covered at time `x`. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The path along `V 0, V 1, …, V n` at unit time for each edge. -/
def polyline (V : ℕ → ℂ) : ℕ → ℝ → ℂ
  | 0,_ => V 0
  | n+1,x => polyline V n x + clamp (x-n) * (V (n+1) - V n)

lemma polyline_cont (V : ℕ → ℂ) (n : ℕ) : Continuous (polyline V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have c : Continuous clamp := by unfold clamp; fun_prop
    exact ih.add ((continuous_ofReal.comp (c.comp (continuous_id.sub continuous_const))).mul
      continuous_const)

lemma polyline_after (V : ℕ → ℂ) (n : ℕ) {x : ℝ} (h : n ≤ x) : polyline V n x = V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at h
    have : clamp (x-n) = 1 := by
      unfold clamp; rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    rw [polyline,ih (by linarith),this,ofReal_one,one_mul,add_sub_cancel]

lemma polyline_on (V : ℕ → ℂ) {n i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    polyline V n (i+t) = V i + t * (V (i+1) - V i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [polyline]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · have : (i:ℝ)+1 ≤ n := by exact_mod_cast h
      have : clamp (i+t-n) = 0 := by
        unfold clamp; exact max_eq_left ((min_le_right _ _).trans (by linarith [ht.2]))
      rw [ih h,this,ofReal_zero,zero_mul,add_zero]
    · have : clamp (i+t-i) = t := by
        unfold clamp; rw [add_sub_cancel_left,min_eq_right ht.2,max_eq_right ht.1]
      rw [polyline_after V i (by linarith [ht.1]),this]

lemma mem_edge {a b z : ℂ} : z ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, a + t*(b-a) = z := by
  rw [segment_eq_image']
  simp only [mem_image,real_smul]

/-- Every point of the circle is reached before the last side ends. -/
lemma circle_start {n : ℕ} (pos : 0 < n) (u : Circle) :
    ∃ y : ℝ, 0 ≤ y ∧ y < n ∧ Wrap (y/n) = u := by
  obtain ⟨x,x0,x1,hx⟩ := Chapter04.Words.rim_position pos u
  have hx : Wrap (x/n) = u := Chapter04.Words.rim_inj hx
  rcases x1.lt_or_eq with k|rfl
  · exact ⟨x,x0,k,hx⟩
  · refine ⟨0,le_rfl,by exact_mod_cast pos,?_⟩
    rw [← hx]
    exact (Chapter04.Words.rim_inj (Chapter04.Words.post_period pos)).symm

/-- Distinct corners in cyclic order; two sides have only corners in common. -/
structure SimplePolygon {n : ℕ} (v : Fin n → ℂ) : Prop where
  sides : 3 ≤ n
  corners : Function.Injective v
  meet : ∀ i j, i ≠ j → segment ℝ (v i) (v (finRotate n i)) ∩
    segment ℝ (v j) (v (finRotate n j)) ⊆ {v i,v (finRotate n i)}

abbrev trace {n : ℕ} (v : Fin n → ℂ) := outline v (finRotate n)

variable {n : ℕ} {v : Fin n → ℂ}

lemma SimplePolygon.moves (h : SimplePolygon v) (i : Fin n) : v (finRotate n i) ≠ v i := by
  have := h.sides
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  intro e
  have e := h.corners e
  rw [finRotate_apply] at e
  have : (1 : Fin (m+1)) = 0 := by simpa using e
  have := congrArg Fin.val this
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)] at this
  simp at this

/-- A simple closed polygon is an embedded circle. -/
theorem SimplePolygon.circle (h : SimplePolygon v) : Nonempty (Circle ≃ₜ trace v) := by
  have pos : 0 < n := by have := h.sides; omega
  have posR : (0:ℝ) < n := by exact_mod_cast pos
  let V (k : ℕ) : ℂ := v ⟨k % n,Nat.mod_lt _ pos⟩
  have here (i : Fin n) : V i = v i := congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have there (i : Fin n) : V (i+1) = v (finRotate n i) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    refine congrArg v (Fin.ext ?_)
    rw [finRotate_apply,Fin.val_add]
    simp
  have closed : polyline V n 0 = polyline V n n := by
    rw [polyline_after V n le_rfl]
    have := polyline_on V pos (t := 0) ⟨le_rfl,zero_le_one⟩
    simp only [Nat.cast_zero,add_zero,ofReal_zero,zero_mul] at this
    rw [this]
    simp [V]
  obtain ⟨γ,hγ⟩ := Chapter04.Words.weave pos _ (polyline_cont V n) closed
  have place (u : Circle) : ∃ i : Fin n, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ u = Wrap ((i+t)/n) ∧
      γ u = v i + t*(v (finRotate n i) - v i) := by
    obtain ⟨y,y0,y1,hy⟩ := circle_start pos u
    have fl : ⌊y⌋₊ < n := (Nat.floor_lt y0).mpr y1
    have t0 : 0 ≤ y - ⌊y⌋₊ := sub_nonneg.mpr (Nat.floor_le y0)
    have t1 : y - ⌊y⌋₊ < 1 := by linarith [Nat.lt_floor_add_one y]
    refine ⟨⟨⌊y⌋₊,fl⟩,y-⌊y⌋₊,t0,t1,?_,?_⟩
    · change u = Wrap ((⌊y⌋₊ + (y-⌊y⌋₊))/n)
      rw [add_sub_cancel,hy]
    · have k := polyline_on V fl ⟨t0,t1.le⟩
      rw [add_sub_cancel] at k
      have a := here ⟨_,fl⟩
      have b := there ⟨_,fl⟩
      simp only at a b
      rw [← hy,hγ y y0 y1.le,k,a,b]
  have inj : Function.Injective γ := by
    intro u w e
    obtain ⟨i,t,t0,t1,rfl,hu⟩ := place u
    obtain ⟨j,s,s0,s1,rfl,hw⟩ := place w
    have start {i : Fin n} {t : ℝ} (t1 : t < 1)
        (k : v i + t*(v (finRotate n i) - v i) ∈ ({v i,v (finRotate n i)} : Set ℂ)) :
        v i + t*(v (finRotate n i) - v i) = v i := by
      rcases k with k|k
      · exact k
      · have : ((t-1:ℝ):ℂ)*(v (finRotate n i) - v i) = 0 := by
          push_cast; linear_combination mem_singleton_iff.mp k
        rcases mul_eq_zero.mp this with q|q
        · have := ofReal_eq_zero.mp q; linarith
        · exact (h.moves i (sub_eq_zero.mp q)).elim
    have same : i = j := by
      by_contra ne
      have mi := (mem_edge (a := v i) (b := v (finRotate n i))).mpr ⟨t,⟨t0,t1.le⟩,rfl⟩
      have mj := (mem_edge (a := v j) (b := v (finRotate n j))).mpr ⟨s,⟨s0,s1.le⟩,rfl⟩
      have eq := hu.symm.trans (e.trans hw)
      have p1 := start t1 (h.meet i j ne ⟨mi,eq ▸ mj⟩)
      have p2 := start s1 (h.meet j i (Ne.symm ne) ⟨mj,eq ▸ mi⟩)
      exact ne (h.corners (p1.symm.trans (eq.trans p2)))
    subst same
    have : ((t-s:ℝ):ℂ)*(v (finRotate n i) - v i) = 0 := by
      push_cast; linear_combination hu.symm.trans (e.trans hw)
    rcases mul_eq_zero.mp this with q|q
    · rw [sub_eq_zero.mp (ofReal_eq_zero.mp q)]
    · exact (h.moves i (sub_eq_zero.mp q)).elim
  have onto : range γ = trace v := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      obtain ⟨i,t,t0,t1,-,e⟩ := place u
      exact mem_iUnion.mpr ⟨i,mem_edge.mpr ⟨t,⟨t0,t1.le⟩,e.symm⟩⟩
    · rintro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      obtain ⟨t,ht,rfl⟩ := mem_edge.mp hi
      have : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      refine ⟨Wrap ((i+t)/n),?_⟩
      rw [hγ _ (add_nonneg (Nat.cast_nonneg _) ht.1) (by linarith [ht.2]),
        polyline_on V i.isLt ht,here,there]
  rw [← onto]
  exact ⟨(γ.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph⟩

/-- The ray from `p` in direction `d`, without its starting point. -/
def ray (p d : ℂ) : Set ℂ := {z | ∃ s : ℝ, 0 < s ∧ p + s*d = z}

/-- How often the ray meets the polygon. -/
def crossings (v : Fin n → ℂ) (p d : ℂ) : ℕ := (trace v ∩ ray p d).ncard

/-- The transverse line meets an edge at most once. -/
lemma hit_once {d a b : ℂ} {s t : ℝ} (ha : cross d a ≠ 0) (hb : cross d b ≠ 0)
    (hs : (s:ℂ)*d ∈ segment ℝ a b) (ht : (t:ℂ)*d ∈ segment ℝ a b) : s = t := by
  have d0 : d ≠ 0 := by rintro rfl; simp [cross] at ha
  have none (s : ℝ) : cross d (s*d) = 0 := by simp [cross]; ring
  obtain ⟨x,y,x0,y0,xy,e⟩ := hs
  obtain ⟨x',y',x0',y0',xy',e'⟩ := ht
  have k := none s
  have k' := none t
  rw [← e,cross_mix] at k
  rw [← e',cross_mix] at k'
  have ne : cross d b - cross d a ≠ 0 := by
    intro q
    have : cross d a = 0 := by linear_combination k - y*q - cross d a*xy
    exact ha this
  have yy : y = y' := by
    have : (y-y')*(cross d b - cross d a) = 0 := by
      linear_combination k - k' - cross d a*(xy-xy')
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ne)
  have xx : x = x' := by linarith
  rw [xx,yy,e'] at e
  exact (ofReal_injective (mul_right_cancel₀ d0 e)).symm

/-- Counting crossing points is counting crossed edges. -/
theorem crossings_parity (h : SimplePolygon v) {p d : ℂ} (hd : Generic v p d) :
    (crossings v p d : ZMod 2) = parity v (finRotate n) p d := by
  let S : Finset (Fin n) := {i | Hit d (v i - p) (v (finRotate n i) - p)}
  have pick (i : Fin n) (hi : i ∈ (S : Set (Fin n))) :
      Hit d (v i - p) (v (finRotate n i) - p) := by simpa [S] using hi
  have count : (S : Set (Fin n)).ncard = (trace v ∩ ray p d).ncard := by
    refine ncard_congr (fun i hi => p + (pick i hi).choose*d) ?_ ?_ ?_
    · intro i hi
      have k := (pick i hi).choose_spec
      exact ⟨mem_iUnion.mpr ⟨i,shifted.mp k.2⟩,_,k.1,rfl⟩
    · intro i j hi hj e
      by_contra ne
      have ki := (pick i hi).choose_spec
      have kj := (pick j hj).choose_spec
      have m := h.meet i j ne ⟨shifted.mp ki.2,e ▸ shifted.mp kj.2⟩
      have none (s : ℝ) (k : Fin n) (e : p + s*d = v k) : False := by
        apply hd k
        rw [← e,add_sub_cancel_left]
        simp [cross]; ring
      rcases m with m|m
      · exact none _ _ m
      · exact none _ _ m
    · rintro _ ⟨hz,s,hs,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      have hit : Hit d (v i - p) (v (finRotate n i) - p) := ⟨s,hs,shifted.mpr hi⟩
      have hi' : i ∈ (S : Set (Fin n)) := by simpa [S] using hit
      refine ⟨i,hi',?_⟩
      rw [hit_once (hd i) (hd _) (pick i hi').choose_spec.2 (shifted.mpr hi)]
  rw [crossings,← count,ncard_coe_finset,parity]
  simp only [S,bit,Finset.natCast_card_filter]

lemma even_bit {k : ℕ} : Even k ↔ (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).symm

/-- The points from which a good ray crosses the polygon an even number of times. -/
def Outside (v : Fin n → ℂ) : Set ℂ :=
  {p | p ∉ trace v ∧ ∃ d, Generic v p d ∧ Even (crossings v p d)}

/-- The points from which a good ray crosses the polygon an odd number of times. -/
def Inside (v : Fin n → ℂ) : Set ℂ :=
  {p | p ∉ trace v ∧ ∃ d, Generic v p d ∧ Odd (crossings v p d)}

lemma corner_on (v : Fin n → ℂ) (i : Fin n) : v i ∈ trace v :=
  mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩

/-- Every point off the polygon has a good ray, all good rays from it give the same
parity, and nearby points give that parity too. -/
theorem p215_l10_plane (h : SimplePolygon v) {p : ℂ} (hp : p ∉ trace v) :
    (∃ d, Generic v p d) ∧
    (∀ d e, Generic v p d → Generic v p e → (Even (crossings v p d) ↔ Even (crossings v p e))) ∧
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ (trace v)ᶜ ∧ ∀ z ∈ U, ∀ d e, Generic v z d →
      Generic v p e → (Even (crossings v z d) ↔ Even (crossings v p e)) := by
  have cl : IsClosed (trace v) := isClosed_iUnion_of_finite fun i => by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨m,hm,-⟩ := generic_exists v (finRotate n) (p := p)
    (by rintro ⟨i,rfl⟩; exact hp (corner_on v i))
  obtain ⟨U,sub,oU,pU⟩ := _root_.eventually_nhds_iff.mp
    ((parity_near hp hm).and (cl.isOpen_compl.mem_nhds hp))
  refine ⟨⟨_,hm⟩,fun d e hd he => ?_,U,oU,pU,fun z hz => (sub z hz).2,fun z hz d e hd he => ?_⟩
  · rw [even_bit,even_bit,crossings_parity h hd,crossings_parity h he,parity_any hp hd he]
  · obtain ⟨⟨g,k⟩,off⟩ := sub z hz
    rw [even_bit,even_bit,crossings_parity h hd,crossings_parity h he,parity_any off hd g,k,
      parity_any hp hm he]
abbrev RayParityIndependentAndLocallyConstant := @p215_l10_plane

lemma open_parity (h : SimplePolygon v) : IsOpen (Outside v) ∧ IsOpen (Inside v) := by
  constructor <;> refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_ <;>
    obtain ⟨off,e,he,c⟩ := hp <;>
    obtain ⟨-,-,U,oU,pU,sub,k⟩ := p215_l10_plane h off <;>
    refine ⟨U,fun z hz => ?_,oU,pU⟩ <;>
    obtain ⟨⟨d,hd⟩,-⟩ := p215_l10_plane h (sub hz)
  · exact ⟨sub hz,d,hd,(k z hz d e hd he).mpr c⟩
  · refine ⟨sub hz,d,hd,?_⟩
    rw [← Nat.not_even_iff_odd] at c ⊢
    exact fun q => c ((k z hz d e hd he).mp q)

/-- Far from the polygon some ray does not meet it at all. -/
lemma far_outside {R : ℝ} (hR : trace v ⊆ ball 0 R) {z : ℂ} (hz : R ≤ ‖z‖) : z ∈ Outside v := by
  have off : z ∉ trace v := fun k => (mem_ball_zero_iff.mp (hR k)).not_ge hz
  obtain ⟨m,hm,-⟩ := generic_exists v (finRotate n) (p := z)
    (by rintro ⟨i,rfl⟩; exact off (corner_on v i))
  have away (d : ℂ) (hd : 0 ≤ z.re*d.re + z.im*d.im) : crossings v z d = 0 := by
    have : trace v ∩ ray z d = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨k,s,hs,rfl⟩
      have k := mem_ball_zero_iff.mp (hR k)
      have big : ‖z‖ ≤ ‖z + s*d‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq,
          normSq_apply,normSq_apply]
        simp only [add_re,add_im,re_ofReal_mul,im_ofReal_mul]
        nlinarith [mul_nonneg hs.le hd,sq_nonneg (s*d.re),sq_nonneg (s*d.im)]
      linarith
    rw [crossings,this,ncard_empty]
  rcases le_total 0 (z.re*1 + z.im*m) with k|k
  · exact ⟨off,⟨1,m⟩,hm,by rw [away _ k]; exact Even.zero⟩
  · refine ⟨off,⟨-1,-m⟩,fun i q => hm i ?_,by rw [away _ (by simp only; linarith)]; exact Even.zero⟩
    simp only [cross] at q ⊢; linarith

/-- On the two sides of an edge the parities differ. -/
lemma inside_nonempty (h : SimplePolygon v) : (Inside v).Nonempty := by
  have pos : 0 < n := by have := h.sides; omega
  let next := finRotate n
  let i : Fin n := ⟨0,pos⟩
  let q : ℂ := v i + ((1/2:ℝ):ℂ)*(v (next i) - v i)
  have qe : q ∈ segment ℝ (v i) (v (next i)) := mem_edge.mpr ⟨_,⟨by norm_num,by norm_num⟩,rfl⟩
  have mv := h.moves i
  have half : ((1/2:ℝ):ℂ) ≠ 0 := by norm_num
  have q0 : q ≠ v i := by
    intro e
    have : ((1/2:ℝ):ℂ)*(v (next i) - v i) = 0 := by linear_combination e
    exact (mul_ne_zero half (sub_ne_zero.mpr mv)) this
  have q1 : q ≠ v (next i) := by
    intro e
    have : ((1/2:ℝ):ℂ)*(v (next i) - v i) = 0 := by
      have two : ((1/2:ℝ):ℂ) = 1/2 := by norm_num
      have e' : v i + ((1/2:ℝ):ℂ)*(v (next i) - v i) = v (next i) := e
      rw [two] at e' ⊢; linear_combination -e'
    exact (mul_ne_zero half (sub_ne_zero.mpr mv)) this
  have only (j : Fin n) (ne : j ≠ i) : q ∉ segment ℝ (v j) (v (next j)) := fun k => by
    rcases h.meet i j ne.symm ⟨qe,k⟩ with e|e
    · exact q0 e
    · exact q1 e
  have corner : q ∉ range v := by
    rintro ⟨j,e⟩
    by_cases ne : j = i
    · exact q0 (by rw [← e,ne])
    · exact only j ne (e ▸ left_mem_segment ℝ _ _)
  obtain ⟨m,hm,tr⟩ := generic_exists v next corner
  let d : ℂ := ⟨1,m⟩
  have d0 : d ≠ 0 := fun e => one_ne_zero (congrArg Complex.re e)
  have near : ∀ᶠ z in 𝓝 q, Generic v z d ∧ ∀ j, j ≠ i →
      z ∉ segment ℝ (v j) (v (next j)) ∧
      (Hit d (v j - z) (v (next j) - z) ↔ Hit d (v j - q) (v (next j) - q)) := by
    have g : ∀ᶠ z in 𝓝 q, Generic v z d := Filter.eventually_all.mpr fun j =>
      (cross_cont (f := fun _ => d) continuous_const
        (continuous_const.sub continuous_id)).continuousAt.eventually_ne (hm j)
    refine g.and (Filter.eventually_all.mpr fun j => ?_)
    by_cases ne : j = i
    · exact Filter.Eventually.of_forall fun z k => (k ne).elim
    · have cl : IsClosed (segment ℝ (v j) (v (next j))) := by
        rw [segment_eq_image']
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      filter_upwards [cl.isOpen_compl.mem_nhds (only j ne),
        hit_near (fun k => only j ne (by simpa using shifted.mp k)) (hm j) (hm (next j))]
        with z a b _
      exact ⟨a,b.2.2⟩
  have line : Filter.Tendsto (fun s : ℝ => q + s*d) (𝓝 0) (𝓝 q) := by
    have : Continuous fun s : ℝ => q + s*d := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp (line.eventually near)
  have g1 := good (y := r/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]; linarith)
  have g2 := good (y := -(r/2)) (by
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (half_pos hr)]; linarith)
  have onq (s t : ℝ) (k : (t:ℂ)*d ∈ segment ℝ (v i - (q+s*d)) (v (next i) - (q+s*d))) :
      s + t = 0 := by
    have k := shifted.mp k
    have k' : ((s+t:ℝ):ℂ)*d ∈ segment ℝ (v i - q) (v (next i) - q) :=
      shifted.mpr (by push_cast; convert k using 1; ring)
    have z' : ((0:ℝ):ℂ)*d ∈ segment ℝ (v i - q) (v (next i) - q) :=
      shifted.mpr (by simpa using qe)
    exact hit_once (hm i) (hm (next i)) k' z'
  have off (s : ℝ) (hs : s ≠ 0) (g : ∀ j, j ≠ i → q + s*d ∉ segment ℝ (v j) (v (next j))) :
      q + s*d ∉ trace v := by
    intro k
    obtain ⟨j,hj⟩ := mem_iUnion.mp k
    by_cases ne : j = i
    · subst ne
      have := onq s 0 (shifted.mpr (by rw [ofReal_zero,zero_mul,add_zero]; exact hj))
      exact hs (by linarith)
    · exact g j ne hj
  have miss : ¬ Hit d (v i - (q+(r/2:ℝ)*d)) (v (next i) - (q+(r/2:ℝ)*d)) := by
    rintro ⟨t,ht,k⟩
    have := onq _ _ k
    linarith
  have hit : Hit d (v i - (q+(-(r/2):ℝ)*d)) (v (next i) - (q+(-(r/2):ℝ)*d)) :=
    ⟨r/2,half_pos hr,shifted.mpr (by push_cast; convert qe using 1; ring)⟩
  have differ : parity v next (q+(-(r/2):ℝ)*d) d = 1 + parity v next (q+(r/2:ℝ)*d) d := by
    rw [parity,parity,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => bit (Hit d (v j - (q+(r/2:ℝ)*d)) _))
        (Finset.mem_univ i)]
    rw [show bit (Hit d (v i - (q+(r/2:ℝ)*d)) (v (next i) - (q+(r/2:ℝ)*d))) = 0 from if_neg miss,
      show bit (Hit d (v i - (q+(-(r/2):ℝ)*d)) (v (next i) - (q+(-(r/2):ℝ)*d))) = 1 from if_pos hit,
      zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => congrArg bit (propext ?_)
    have ne := Finset.ne_of_mem_erase hj
    exact (g2.2 j ne).2.trans (g1.2 j ne).2.symm
  have o1 := off (r/2) (half_pos hr).ne' fun j ne => (g1.2 j ne).1
  have o2 := off (-(r/2)) (neg_ne_zero.mpr (half_pos hr).ne') fun j ne => (g2.2 j ne).1
  by_cases c : Even (crossings v (q+(r/2:ℝ)*d) d)
  · refine ⟨_,o2,d,g2.1,?_⟩
    rw [← Nat.not_even_iff_odd,even_bit,crossings_parity h g2.1,differ,
      ← crossings_parity h g1.1,even_bit.mp c]
    decide
  · exact ⟨_,o1,d,g1.1,Nat.not_even_iff_odd.mp c⟩

/-- For a simple closed polygon the points outside form the unbounded component of
the complement, and the points inside form the bounded one. -/
theorem theorem_10_14_polygon (h : SimplePolygon v) :
    separates (trace v) (Outside v) (Inside v) := by
  obtain ⟨A,B,s⟩ := theorem_10_14 (trace v) h.circle
  obtain ⟨cover,disj,nA,nB,uA,bB,cA,cB⟩ := s
  have part : Outside v ∪ Inside v = (trace v)ᶜ := by
    ext p
    constructor
    · rintro (k|k) <;> exact k.1
    · intro hp
      obtain ⟨⟨d,hd⟩,-⟩ := p215_l10_plane h hp
      rcases Nat.even_or_odd (crossings v p d) with k|k
      · exact .inl ⟨hp,d,hd,k⟩
      · exact .inr ⟨hp,d,hd,k⟩
  have apart : Disjoint (Outside v) (Inside v) := disjoint_left.mpr fun p hp hq => by
    obtain ⟨off,d,hd,c⟩ := hp
    obtain ⟨-,e,he,c'⟩ := hq
    exact Nat.not_even_iff_odd.mpr c' (((p215_l10_plane h off).2.1 d e hd he).mp c)
  obtain ⟨oE,oO⟩ := open_parity h
  have pick (S : Set ℂ) (sub : S ⊆ (trace v)ᶜ) (pS : IsPreconnected S) :
      S ⊆ Outside v ∨ S ⊆ Inside v :=
    pS.subset_or_subset oE oO apart (part.symm ▸ sub)
  have subA : A ⊆ (trace v)ᶜ := cover ▸ subset_union_left
  have subB : B ⊆ (trace v)ᶜ := cover ▸ subset_union_right
  have pA : IsPreconnected A := by
    obtain ⟨a,ha⟩ := nA
    have k := isPreconnected_connectedComponentIn (F := (trace v)ᶜ) (x := a)
    rwa [cA a ha] at k
  have pB : IsPreconnected B := by
    obtain ⟨b,hb⟩ := nB
    have k := isPreconnected_connectedComponentIn (F := (trace v)ᶜ) (x := b)
    rwa [cB b hb] at k
  have bd : IsBounded (trace v) := isBounded_iUnion.mpr fun i => by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isBounded
  obtain ⟨R,hR⟩ := bd.subset_ball 0
  have AE : A ⊆ Outside v := by
    refine (pick A subA pA).resolve_right fun k => uA ((isBounded_ball (x := (0:ℂ)) (r := R)).subset
      fun z hz => mem_ball_zero_iff.mpr (lt_of_not_ge fun le => ?_))
    exact disjoint_left.mp apart (far_outside hR le) (k hz)
  have BO : B ⊆ Inside v := by
    refine (pick B subB pB).resolve_left fun k => ?_
    obtain ⟨z,hz⟩ := inside_nonempty h
    have : z ∈ A ∪ B := cover ▸ hz.1
    rcases this with q|q
    · exact disjoint_left.mp apart (AE q) hz
    · exact disjoint_left.mp apart (k q) hz
  have eA : A = Outside v := Subset.antisymm AE fun z hz => by
    have : z ∈ A ∪ B := cover ▸ hz.1
    exact this.resolve_right fun q => disjoint_left.mp apart hz (BO q)
  have eB : B = Inside v := Subset.antisymm BO fun z hz => by
    have : z ∈ A ∪ B := cover ▸ hz.1
    exact this.resolve_left fun q => disjoint_left.mp apart (AE q) hz
  rw [← eA,← eB]
  exact ⟨cover,disj,nA,nB,uA,bB,cA,cB⟩
abbrev PolygonalJordanCurveTheorem := @theorem_10_14_polygon

end
end Kinsey.TopologyOfSurfaces.Chapter10
