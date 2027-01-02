import Kinsey.TopologyOfSurfaces.Chapter10.PlaneNets
import Kinsey.TopologyOfSurfaces.Chapter10.ArcJoins

/-!
The annulus theorem in the plane: a loop inside the circle of radius two can be made
the unit circle by a homeomorphism which fixes everything outside the larger circle.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology Function
noncomputable section

lemma Arc.core {X : Type*} [TopologicalSpace X] {A : Set X} {a b : X} (h : Arc A a b) :
    IsPreconnected (A \ {a,b}) := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := h
  have e : range γ \ {γ 0,γ 1} = γ '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨t,rfl⟩,n⟩
      refine ⟨t,⟨lt_of_le_of_ne t.2.1 fun e => n (Or.inl (congrArg γ e.symm)),
        lt_of_le_of_ne t.2.2 fun e => n (Or.inr (congrArg γ e))⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,rfl⟩,?_⟩
      rintro (e | e)
      · exact ht.1.ne' (i e)
      · exact ht.2.ne (i e)
  rw [e]
  exact isPreconnected_Ioo.image _ γ.continuous.continuousOn

/-- An arc with its ends on a crosscut lies on one side of it. -/
lemma one_side {C₁ C₂ S J : Set ℂ} {c d a b : ℂ} (c1 : Arc C₁ c d) (c2 : Arc C₂ c d)
    (s : Arc S c d) (cc : C₁ ∩ C₂ ⊆ {c,d}) (across : S ⊆ inside (C₁ ∪ C₂) ∪ {c,d})
    (j : Arc J a b) (sub : J \ {a,b} ⊆ inside (C₁ ∪ C₂) \ S) :
    J ⊆ inside (C₁ ∪ S) ∪ {a,b} ∨ J ⊆ inside (C₂ ∪ S) ∪ {a,b} := by
  obtain ⟨l1,l2,-,e⟩ := theta c1 c2 s cc across
  obtain ⟨m,hm,ma,mb⟩ := j.middle
  have mc : m ∈ J \ {a,b} := ⟨hm,by rintro (k | k); exacts [ma k,mb k]⟩
  have back {T : Set ℂ} (h : J \ {a,b} ⊆ T) : J ⊆ T ∪ {a,b} := fun z hz => by
    by_cases k : z ∈ ({a,b} : Set ℂ)
    · exact Or.inr k
    · exact Or.inl (h ⟨hz,k⟩)
  have free {D : Set ℂ} (hD : D ⊆ C₁ ∪ C₂) : ∀ z ∈ J \ {a,b}, z ∉ D ∪ S := by
    rintro z hz (k | k)
    · exact (sub hz).1.1 (hD k)
    · exact (sub hz).2 k
  rcases e.ge (sub mc) with k | k
  · exact Or.inl (back (stay_inside l1 j.core (free subset_union_left) mc k))
  · exact Or.inr (back (stay_inside l2 j.core (free subset_union_right) mc k))

lemma big_loop : Loop (sphere (0:ℂ) 2) := by
  have h : range (fun z : Circle => 2*(z:ℂ)) = sphere (0:ℂ) 2 := by
    ext w
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨z,rfl⟩
      rw [norm_mul,Circle.norm_coe]; norm_num
    · intro hw
      refine ⟨⟨w/2,mem_sphere_zero_iff_norm.mpr (by rw [norm_div,hw]; norm_num)⟩,?_⟩
      change 2*(w/2) = w
      ring
  rw [← h]
  refine loop_of_map ?_ fun x y e => Circle.ext (mul_left_cancel₀ two_ne_zero e)
  exact continuous_const.mul
    (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ))

lemma big_inside : inside (sphere (0:ℂ) 2) = ball 0 2 := by
  refine inside_unique big_loop isOpen_ball
    ⟨⟨0,mem_ball_self two_pos⟩,(convex_ball 0 2).isPreconnected⟩ isBounded_ball
    (fun z hz k => (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp k)) ?_
  rw [frontier_ball _ two_ne_zero]

/-- A ray of a homeomorphic picture of the plane, up to the circle of radius two. -/
lemma exit (F : ℂ ≃ₜ ℂ) (u : Circle) (small : ‖F u‖ < 2) :
    ∃ c, ‖c‖ = 2 ∧ ∃ A, Arc A c (F u) ∧ (∀ z ∈ A, ∃ t : ℝ, 1 ≤ t ∧ z = F (t*u)) ∧
      ∀ z ∈ A, ‖z‖ < 2 ∨ z = c := by
  obtain ⟨r,hr⟩ := ((isCompact_closedBall (0:ℂ) 2).image F.symm.continuous).isBounded.exists_norm_le
  let R : ℝ := max 1 (r+1)
  have R1 : 1 ≤ R := le_max_left _ _
  have big : 2 < ‖F (R*u)‖ := by
    by_contra n
    have := hr _ ⟨F (R*u),mem_closedBall_zero_iff.mpr (not_lt.mp n),rfl⟩
    rw [F.symm_apply_apply,norm_mul,Circle.norm_coe,mul_one,norm_real,
      Real.norm_of_nonneg (by linarith)] at this
    linarith [le_max_right 1 (r+1)]
  have R2 : 1 < R := R1.lt_of_ne fun e => by
    rw [← e,ofReal_one,one_mul] at big
    linarith
  let γ : C(unitInterval,ℂ) := ⟨fun s => F (((1+s*(R-1) : ℝ):ℂ)*u),by
    exact F.continuous.comp (by fun_prop)⟩
  have iγ : Injective γ := fun s t e => by
    have e := mul_right_cancel₀ (Circle.coe_ne_zero u) (F.injective e)
    have e : 1+(s:ℝ)*(R-1) = 1+t*(R-1) := Complex.ofReal_injective e
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr R2).ne' (add_left_cancel e))
  have g0 : γ 0 = F u := by
    change F (((1+0*(R-1) : ℝ):ℂ)*u) = F u
    rw [zero_mul,add_zero,ofReal_one,one_mul]
  have g1 : γ 1 = F (R*u) := by
    change F (((1+1*(R-1) : ℝ):ℂ)*u) = F (R*u)
    rw [show 1+1*(R-1) = R by ring]
  have a : Arc (range γ) (F u) (F (R*u)) := ⟨γ,iγ,g0,g1,rfl⟩
  obtain ⟨B,sub,p,hp,c,hc,arc,-,meet⟩ := a.gap (P := {F u}) (Q := {z | 2 ≤ ‖z‖}) isClosed_singleton
    (isClosed_le continuous_const continuous_norm) (fun x _ hx k => by
      rw [mem_singleton_iff.mp hx] at k; exact absurd small (not_lt.mpr k)) rfl big.le
  obtain rfl : p = F u := hp
  have c2 : ‖c‖ = 2 := by
    obtain ⟨w,hw,e⟩ := arc.connected.intermediate_value arc.left arc.right
      continuous_norm.continuousOn ⟨small.le,hc⟩
    have : w = c := meet ⟨hw,(show (2:ℝ) ≤ ‖w‖ from e.ge)⟩
    rw [← this]; exact e
  refine ⟨c,c2,B,arc.symm,fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨s,rfl⟩ := sub hz
    refine ⟨1+s*(R-1),?_,rfl⟩
    have := mul_nonneg s.2.1 (by linarith : 0 ≤ R-1)
    linarith
  · rcases lt_or_ge ‖z‖ 2 with h | h
    · exact Or.inl h
    · exact Or.inr (meet ⟨hz,h⟩)

/-- Any loop inside the circle of radius two is the inner loop of a net. -/
lemma net_exists {J : Set ℂ} (h : Loop J) (sub : J ⊆ ball 0 2) :
    ∃ C₁ C₂ A J₁ J₂ B c d a b, Net C₁ C₂ A J₁ J₂ B c d a b ∧ C₁ ∪ C₂ = sphere 0 2 ∧
      J₁ ∪ J₂ = J := by
  obtain ⟨g,cg,ig,rfl⟩ := h.map
  obtain ⟨F,hF,-⟩ := schoenflies cg ig
  have onJ {t : ℝ} (ht : 1 ≤ t) {u : Circle} (k : F (t*u) ∈ range g) : t = 1 := by
    obtain ⟨v,hv⟩ := k
    rw [← hF v] at hv
    have := congrArg norm (F.injective hv)
    rw [Circle.norm_coe,norm_mul,Circle.norm_coe,mul_one,norm_real,
      Real.norm_of_nonneg (by linarith)] at this
    exact this.symm
  have sm (u : Circle) : ‖F u‖ < 2 := by
    rw [hF]; exact mem_ball_zero_iff.mp (sub ⟨u,rfl⟩)
  obtain ⟨c,c2,A,ca,rA,oA⟩ := exit F 1 (sm 1)
  obtain ⟨d,d2,B,db,rB,oB⟩ := exit F (-1) (sm (-1))
  have AB : Disjoint A B := disjoint_left.mpr fun z hA hB => by
    obtain ⟨s,s1,rfl⟩ := rA z hA
    obtain ⟨t,t1,e⟩ := rB _ hB
    have e := F.injective e
    rw [show (((1:Circle)):ℂ) = 1 from rfl,show (((-1:Circle)):ℂ) = -1 from rfl,mul_one,mul_neg,
      mul_one] at e
    have : s = -t := by exact_mod_cast e
    linarith
  have cd : c ≠ d := fun e => disjoint_left.mp AB ca.left (e ▸ db.left)
  have ab : F (1:Circle) ≠ F (-1:Circle) := fun e => disjoint_left.mp AB ca.right (e ▸ db.right)
  obtain ⟨J₁,J₂,j1,j2,jj,eJ⟩ := h.split (p := F (1:Circle)) (q := F (-1:Circle))
    ⟨1,(hF 1).symm⟩ ⟨-1,(hF (-1)).symm⟩ ab
  obtain ⟨X,Y,x,y,xy,eC⟩ := big_loop.split (mem_sphere_zero_iff_norm.mpr c2)
    (mem_sphere_zero_iff_norm.mpr d2) cd
  have aj : A ∩ range g ⊆ {F (1:Circle)} := by
    rintro z ⟨hz,k⟩
    obtain ⟨t,t1,rfl⟩ := rA z hz
    rw [onJ t1 k,ofReal_one,one_mul]; rfl
  have bj : B ∩ range g ⊆ {F (-1:Circle)} := by
    rintro z ⟨hz,k⟩
    obtain ⟨t,t1,rfl⟩ := rB z hz
    rw [onJ t1 k,ofReal_one,one_mul]; rfl
  have ac : A ∩ sphere 0 2 ⊆ {c} := fun z ⟨hz,k⟩ =>
    (oA z hz).resolve_left (mem_sphere_zero_iff_norm.mp k).not_lt
  have bc : B ∩ sphere 0 2 ⊆ {d} := fun z ⟨hz,k⟩ =>
    (oB z hz).resolve_left (mem_sphere_zero_iff_norm.mp k).not_lt
  have jc : Disjoint (range g) (sphere (0:ℂ) 2) := disjoint_left.mpr fun z hz k =>
    (mem_ball_zero_iff.mp (sub hz)).ne (mem_sphere_zero_iff_norm.mp k)
  have first : (A ∪ J₁) ∪ B ⊆ ball 0 2 ∪ {c,d} := by
    rintro z ((k | k) | k)
    · exact (oA z k).imp mem_ball_zero_iff.mpr Or.inl
    · exact Or.inl (sub (eJ ▸ Or.inl k))
    · exact (oB z k).imp mem_ball_zero_iff.mpr Or.inr
  have path : Arc ((A ∪ J₁) ∪ B) c d := by
    refine (ca.append j1 fun z hz => aj ⟨hz.1,eJ ▸ Or.inl hz.2⟩).append db.symm ?_
    rintro z ⟨k | k,l⟩
    · exact (disjoint_left.mp AB k l).elim
    · exact bj ⟨l,eJ ▸ Or.inl k⟩
  have core : J₂ \ {F (1:Circle),F (-1:Circle)} ⊆ ball 0 2 \ ((A ∪ J₁) ∪ B) := by
    rintro z ⟨hz,n⟩
    have m : z ∈ range g := eJ ▸ Or.inr hz
    refine ⟨sub m,?_⟩
    rintro ((k | k) | k)
    · exact n (Or.inl (aj ⟨k,m⟩))
    · exact n (jj ⟨k,hz⟩)
    · exact n (Or.inr (bj ⟨k,m⟩))
  have mk {C₁ C₂ : Set ℂ} (c1 : Arc C₁ c d) (c2 : Arc C₂ c d) (cc : C₁ ∩ C₂ ⊆ {c,d})
      (e : C₁ ∪ C₂ = sphere 0 2)
      (s : J₂ ⊆ inside (C₂ ∪ ((A ∪ J₁) ∪ B)) ∪ {F (1:Circle),F (-1:Circle)}) :
      Net C₁ C₂ A J₁ J₂ B c d (F (1:Circle)) (F (-1:Circle)) :=
    ⟨c1,c2,cc,ca,db.symm,j1,j2,jj,eJ ▸ aj,eJ ▸ bj,AB,e ▸ ac,e ▸ bc,by rw [eJ,e]; exact jc,
      by rw [e,big_inside]; exact first,s⟩
  rcases one_side x y path xy (by rw [eC,big_inside]; exact first) j2
    (by rw [eC,big_inside]; exact core) with k | k
  · exact ⟨Y,X,A,J₁,J₂,B,c,d,_,_,mk y x (inter_comm X Y ▸ xy) (union_comm X Y ▸ eC) k,
      union_comm X Y ▸ eC,eJ⟩
  · exact ⟨X,Y,A,J₁,J₂,B,c,d,_,_,mk x y xy eC k,eC,eJ⟩

/-- The net of the unit circle with two given radial segments. -/
lemma round_net {C₁ C₂ : Set ℂ} {c d : ℂ} (c1 : Arc C₁ c d) (c2 : Arc C₂ c d)
    (cc : C₁ ∩ C₂ ⊆ {c,d}) (e : C₁ ∪ C₂ = sphere 0 2) :
    ∃ A J₁ J₂ B a b, Net C₁ C₂ A J₁ J₂ B c d a b ∧ J₁ ∪ J₂ = sphere 0 1 := by
  let m (t : ℝ) (z : ℂ) : ℂ := (t:ℂ)*z
  have nm {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ = 2) : ‖m t z‖ = t*2 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg ht,hz]
  have on1 {z : ℂ} (h : z ∈ C₁) : ‖z‖ = 2 := mem_sphere_zero_iff_norm.mp (e ▸ Or.inl h)
  have on2 {z : ℂ} (h : z ∈ C₂) : ‖z‖ = 2 := mem_sphere_zero_iff_norm.mp (e ▸ Or.inr h)
  have same {s t : ℝ} (hs : 1/2 ≤ s) (ht : 1/2 ≤ t) {x y : ℂ} (hx : ‖x‖ = 2) (hy : ‖y‖ = 2)
      (h : m s x = m t y) : s = t ∧ x = y := by
    have := congrArg norm h
    rw [nm (by linarith) hx,nm (by linarith) hy] at this
    obtain rfl : s = t := by linarith
    exact ⟨rfl,mul_left_cancel₀ (ofReal_ne_zero.mpr (by linarith)) h⟩
  let ray (x : ℂ) : Set ℂ := range fun s : unitInterval => m (1-s/2) x
  have ray_arc {x : ℂ} (hx : ‖x‖ = 2) : Arc (ray x) x (m (1/2) x) := by
    refine ⟨⟨fun s => m (1-s/2) x,by fun_prop⟩,fun s t h => ?_,?_,?_,rfl⟩
    · have s1 := s.2.2; have t1 := t.2.2
      have := (same (by linarith) (by linarith) hx hx h).1
      exact Subtype.ext (by linarith)
    · change m (1-0/2) x = x
      simp [m]
    · change m (1-1/2) x = m (1/2) x
      norm_num
  have on_ray {x z : ℂ} (h : z ∈ ray x) : ∃ t : ℝ, 1/2 ≤ t ∧ t ≤ 1 ∧ z = m t x := by
    obtain ⟨s,rfl⟩ := h
    exact ⟨_,by linarith [s.2.2],by linarith [s.2.1],rfl⟩
  have hi : Injective (m (1/2)) := fun x y h => mul_left_cancel₀ (by norm_num) h
  have hc : Continuous (m (1/2)) := by fun_prop
  have nc := on1 c1.left
  have nd := on1 c1.right
  have j1 := c1.image hc hi.injOn
  have j2 := c2.image hc hi.injOn
  have eJ : m (1/2) '' C₁ ∪ m (1/2) '' C₂ = sphere 0 1 := by
    rw [← image_union,e]
    ext w
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [nm (by norm_num) (mem_sphere_zero_iff_norm.mp hz)]; norm_num
    · intro hw
      refine ⟨2*w,mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,hw]; norm_num),?_⟩
      change ((1/2:ℝ):ℂ)*(2*w) = w
      push_cast; ring
  have AB : Disjoint (ray c) (ray d) := disjoint_left.mpr fun z hz k => by
    obtain ⟨s,s1,-,rfl⟩ := on_ray hz
    obtain ⟨t,t1,-,h⟩ := on_ray k
    exact c1.ne (same s1 t1 nc nd h).2
  have inner {x z : ℂ} (hz : z ∈ ray x) (hx : ‖x‖ = 2) (k : z ∈ sphere (0:ℂ) 1) :
      z = m (1/2) x := by
    obtain ⟨t,t1,-,rfl⟩ := on_ray hz
    rw [mem_sphere_zero_iff_norm,nm (by linarith) hx] at k
    rw [show t = 1/2 by linarith]
  have outer {x z : ℂ} (hz : z ∈ ray x) (hx : ‖x‖ = 2) : ‖z‖ < 2 ∨ z = x := by
    obtain ⟨t,t1,t2,rfl⟩ := on_ray hz
    rcases t2.lt_or_eq with h | rfl
    · left; rw [nm (by linarith) hx]; linarith
    · right; simp [m]
  have small {z : ℂ} (k : z ∈ sphere (0:ℂ) 1) : ‖z‖ < 2 := by
    rw [mem_sphere_zero_iff_norm.mp k]; norm_num
  have sm1 {z : ℂ} (k : z ∈ m (1/2) '' C₁) : z ∈ sphere (0:ℂ) 1 := eJ ▸ Or.inl k
  have sm2 {z : ℂ} (k : z ∈ m (1/2) '' C₂) : z ∈ sphere (0:ℂ) 1 := eJ ▸ Or.inr k
  have jj : m (1/2) '' C₁ ∩ m (1/2) '' C₂ ⊆ {m (1/2) c,m (1/2) d} := by
    rw [← image_inter hi]
    rintro _ ⟨z,hz,rfl⟩
    exact (cc hz).imp (congrArg _) (congrArg _)
  have aj : ray c ∩ sphere 0 1 ⊆ {m (1/2) c} := fun z hz => inner hz.1 nc hz.2
  have bj : ray d ∩ sphere 0 1 ⊆ {m (1/2) d} := fun z hz => inner hz.1 nd hz.2
  have first : (ray c ∪ m (1/2) '' C₁) ∪ ray d ⊆ ball 0 2 ∪ {c,d} := by
    rintro z ((k | k) | k)
    · exact (outer k nc).imp mem_ball_zero_iff.mpr Or.inl
    · exact Or.inl (mem_ball_zero_iff.mpr (small (sm1 k)))
    · exact (outer k nd).imp mem_ball_zero_iff.mpr Or.inr
  have path : Arc ((ray c ∪ m (1/2) '' C₁) ∪ ray d) c d := by
    refine ((ray_arc nc).append j1 fun z hz => aj ⟨hz.1,sm1 hz.2⟩).append (ray_arc nd).symm ?_
    rintro z ⟨k | k,l⟩
    · exact (disjoint_left.mp AB k l).elim
    · exact bj ⟨l,sm1 k⟩
  have across : (ray c ∪ m (1/2) '' C₁) ∪ ray d ⊆ inside (C₁ ∪ C₂) ∪ {c,d} := by
    rw [e,big_inside]; exact first
  have core : m (1/2) '' C₂ \ {m (1/2) c,m (1/2) d} ⊆
      inside (C₁ ∪ C₂) \ ((ray c ∪ m (1/2) '' C₁) ∪ ray d) := by
    rw [e,big_inside]
    rintro z ⟨hz,n⟩
    refine ⟨mem_ball_zero_iff.mpr (small (sm2 hz)),?_⟩
    rintro ((k | k) | k)
    · exact n (Or.inl (aj ⟨k,sm2 hz⟩))
    · exact n (jj ⟨k,hz⟩)
    · exact n (Or.inr (bj ⟨k,sm2 hz⟩))
  have second : m (1/2) '' C₂ ⊆ inside (C₂ ∪ ((ray c ∪ m (1/2) '' C₁) ∪ ray d)) ∪
      {m (1/2) c,m (1/2) d} := by
    refine (one_side c1 c2 path cc across j2 core).resolve_left fun bad => ?_
    obtain ⟨l1,-,-,parts⟩ := theta c1 c2 path cc across
    obtain ⟨x,hx,xc,xd⟩ := c2.middle
    have nx := on2 hx
    have x1 : x ∉ C₁ := fun k => (cc ⟨k,hx⟩).elim xc xd
    have off (t : ℝ) (t1 : 1/2 ≤ t) : m t x ∉ (ray c ∪ m (1/2) '' C₁) ∪ ray d := by
      rintro ((k | ⟨y,hy,k⟩) | k)
      · obtain ⟨s,s1,-,h⟩ := on_ray k
        exact xc (same t1 s1 nx nc h).2
      · exact x1 ((same le_rfl t1 (on1 hy) nx k).2 ▸ hy)
      · obtain ⟨s,s1,-,h⟩ := on_ray k
        exact xd (same t1 s1 nx nd h).2
    have start : m (1/2) x ∈ inside (C₁ ∪ ((ray c ∪ m (1/2) '' C₁) ∪ ray d)) := by
      refine (bad ⟨x,hx,rfl⟩).resolve_right ?_
      rintro (k | k)
      · exact xc (hi k)
      · exact xd (hi k)
    have run : (fun t => m t x) '' Ico (1/2) 1 ⊆
        inside (C₁ ∪ ((ray c ∪ m (1/2) '' C₁) ∪ ray d)) := by
      refine stay_inside l1 (isPreconnected_Ico.image _ (by fun_prop)) ?_
        ⟨1/2,⟨le_rfl,by norm_num⟩,rfl⟩ start
      rintro _ ⟨t,ht,rfl⟩ (k | k)
      · have := on1 k
        change ‖m t x‖ = 2 at this
        rw [nm (by linarith [ht.1]) nx] at this
        linarith [ht.2]
      · exact off t ht.1 k
    have lim : x ∈ closure (inside (C₁ ∪ ((ray c ∪ m (1/2) '' C₁) ∪ ray d))) := by
      have one : (1:ℝ) ∈ closure (Ico (1/2:ℝ) 1) := by
        rw [closure_Ico (by norm_num)]; exact ⟨by norm_num,le_rfl⟩
      have := map_mem_closure (f := fun t : ℝ => m t x) (by fun_prop) one
        fun t ht => run ⟨t,ht,rfl⟩
      simpa [m] using this
    rw [inside_closure l1] at lim
    rcases lim with k | k | k
    · have := (parts.le (Or.inl k)).1
      rw [e,big_inside,mem_ball_zero_iff,nx] at this
      exact lt_irrefl _ this
    · exact x1 k
    · refine off 1 (by norm_num) ?_
      simpa [m] using k
  refine ⟨ray c,_,_,ray d,_,_,⟨c1,c2,cc,ray_arc nc,(ray_arc nd).symm,j1,j2,jj,?_,?_,AB,?_,?_,?_,
    across,second⟩,eJ⟩
  · rw [eJ]; exact aj
  · rw [eJ]; exact bj
  · rw [e]; exact fun z hz => (outer hz.1 nc).resolve_left (mem_sphere_zero_iff_norm.mp hz.2).not_lt
  · rw [e]; exact fun z hz => (outer hz.1 nd).resolve_left (mem_sphere_zero_iff_norm.mp hz.2).not_lt
  · rw [eJ,e]
    exact disjoint_left.mpr fun z hz k => (small hz).ne (mem_sphere_zero_iff_norm.mp k)

lemma inside_within {J : Set ℂ} (h : Loop J) {r : ℝ} (sub : J ⊆ ball 0 r) :
    inside J ⊆ ball 0 r := by
  intro w hw
  by_contra k
  have k : r ≤ ‖w‖ := not_lt.mp fun l => k (mem_ball_zero_iff.mpr l)
  have big {t : ℝ} (ht : t ∈ Ici (1:ℝ)) : ‖(t:ℂ)*w‖ = t*‖w‖ := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans ht)]
  have run : (fun t : ℝ => (t:ℂ)*w) '' Ici 1 ⊆ inside J := by
    refine stay_inside h (isPreconnected_Ici.image _ (by fun_prop)) ?_
      ⟨1,self_mem_Ici,by simp⟩ hw
    rintro _ ⟨t,ht,rfl⟩ l
    have := mem_ball_zero_iff.mp (sub l)
    change ‖(t:ℂ)*w‖ < r at this
    rw [big ht] at this
    nlinarith [norm_nonneg w,show (1:ℝ) ≤ t from ht]
  have pos : 0 < ‖w‖ := by
    obtain ⟨x,hx,-⟩ := h.nontrivial
    exact (norm_nonneg x).trans_lt ((mem_ball_zero_iff.mp (sub hx)).trans_le k)
  obtain ⟨R,hR⟩ := (inside_bounded h).exists_norm_le
  have ht : max 1 ((R+1)/‖w‖) ∈ Ici (1:ℝ) := mem_Ici.mpr (le_max_left _ _)
  have := hR _ (run ⟨_,ht,rfl⟩)
  change ‖((max 1 ((R+1)/‖w‖) : ℝ):ℂ)*w‖ ≤ R at this
  rw [big ht] at this
  have l := mul_le_mul_of_nonneg_right (le_max_right 1 ((R+1)/‖w‖)) pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at l
  linarith

/-- A loop inside the circle of radius two can be made round without moving anything outside. -/
theorem round_off {J : Set ℂ} (h : Loop J) (sub : J ⊆ ball 0 2) :
    ∃ E : ℂ ≃ₜ ℂ, E '' inside J = ball 0 1 ∧ ∀ z ∉ closedBall (0:ℂ) 2, E z = z := by
  classical
  obtain ⟨C₁,C₂,A,J₁,J₂,B,c,d,a,b,n,eC,rfl⟩ := net_exists h sub
  obtain ⟨A',J₁',J₂',B',a',b',m,eJ⟩ := round_net n.c1 n.c2 n.cc eC
  obtain ⟨E,cE,iE,oE,fix,deep⟩ := net_fit n m
  have es : sheet (C₁ ∪ C₂) = closedBall (0:ℂ) 2 := by
    rw [eC,sheet,big_inside,ball_union_sphere]
  rw [es] at cE iE oE
  rw [eC] at fix
  rw [eJ,circle_inside] at deep
  let G : ℂ → ℂ := (closedBall (0:ℂ) 2).piecewise E id
  have gI {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 2) : G z = E z := piecewise_eq_of_mem _ _ _ hz
  have gO {z : ℂ} (hz : z ∉ closedBall (0:ℂ) 2) : G z = z := piecewise_eq_of_notMem _ _ _ hz
  have cG : Continuous G := by
    refine continuous_piecewise (fun z hz => ?_) (by rwa [isClosed_closedBall.closure_eq])
      continuous_id.continuousOn
    rw [frontier_closedBall _ two_ne_zero] at hz
    exact fix z hz
  have keep {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 2) : E z ∈ closedBall (0:ℂ) 2 := oE ▸ ⟨z,hz,rfl⟩
  have iG : Injective G := fun x y e => by
    by_cases hx : x ∈ closedBall (0:ℂ) 2 <;> by_cases hy : y ∈ closedBall (0:ℂ) 2
    · rw [gI hx,gI hy] at e; exact iE hx hy e
    · rw [gI hx,gO hy] at e; exact (hy (e ▸ keep hx)).elim
    · rw [gO hx,gI hy] at e; exact (hx (e.symm ▸ keep hy)).elim
    · rwa [gO hx,gO hy] at e
  have sG : Surjective G := fun w => by
    by_cases hw : w ∈ closedBall (0:ℂ) 2
    · obtain ⟨z,hz,e⟩ := oE.ge hw
      exact ⟨z,(gI hz).trans e⟩
    · exact ⟨w,gO hw⟩
  have pG : IsProperMap G := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨cG,Filter.Tendsto.congr' ?_ Filter.tendsto_id⟩
    filter_upwards [(isCompact_closedBall (0:ℂ) 2).compl_mem_cocompact] with z hz
    exact (gO hz).symm
  refine ⟨(Equiv.ofBijective G ⟨iG,sG⟩).toHomeomorphOfContinuousClosed cG pG.isClosedMap,?_,
    fun z hz => gO hz⟩
  rw [← deep]
  refine image_congr fun z hz => gI ?_
  have big := inside_within h sub
  exact ball_subset_closedBall (big hz)

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
