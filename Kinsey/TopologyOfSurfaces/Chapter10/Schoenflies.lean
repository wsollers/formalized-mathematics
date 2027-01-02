import Kinsey.TopologyOfSurfaces.Chapter10.TileMeshes
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
The Schoenflies theorem. Finer and finer paired tilings of the round disc and of the
inside of a Jordan curve have a homeomorphism as their limit. The outside is treated
by an inversion.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs Function Filter
noncomputable section

lemma sheet_closure {C : Set ℂ} (h : Loop C) : sheet C = closure (inside C) :=
  (inside_closure h).symm

/-- Both shadows of all tiles have diameter at most `ε`. -/
def Small (f : Pair → ℂ) (ε : ℝ) (T : Set (Set Pair)) : Prop :=
  ∀ K ∈ T, ∀ x ∈ inside (f '' K), ∀ y ∈ inside (f '' K), dist x y ≤ ε

section
variable {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}

lemma Stage.small (s : Stage f g G R T) {ε : ℝ} (h : Small f ε T) {K : Set Pair} (hK : K ∈ T)
    {x y : ℂ} (hx : x ∈ sheet (f '' K)) (hy : y ∈ sheet (f '' K)) : dist x y ≤ ε := by
  rw [sheet_closure (s.shadow hK)] at hx hy
  have cl : IsClosed {p : ℂ × ℂ | dist p.1 p.2 ≤ ε} :=
    isClosed_le (by fun_prop) continuous_const
  have := closure_minimal (s := inside (f '' K) ×ˢ inside (f '' K))
    (fun p hp => h K hK _ hp.1 _ hp.2 : _ ⊆ {p : ℂ × ℂ | dist p.1 p.2 ≤ ε}) cl
  rw [closure_prod_eq] at this
  exact this (mk_mem_prod hx hy)

/-- Tiles which meet in one shadow meet in the other. -/
lemma Stage.close (s : Stage f g G R T) {ε : ℝ} (h : Small g ε T) {K L : Set Pair}
    (hK : K ∈ T) (hL : L ∈ T) {x y y' : ℂ} (xK : x ∈ sheet (f '' K)) (xL : x ∈ sheet (f '' L))
    (hy : y ∈ sheet (g '' K)) (hy' : y' ∈ sheet (g '' L)) : dist y y' ≤ ε+ε := by
  have meet : ∃ v, v ∈ sheet (g '' K) ∧ v ∈ sheet (g '' L) := by
    rcases xK with a | ⟨p,hp,a⟩ <;> rcases xL with b | ⟨q,hq,b⟩
    · rw [s.same hK hL a b] at hy ⊢
      exact ⟨y,hy,hy⟩
    · exact absurd ⟨q,s.within L hL hq,b⟩ (s.left.free K hK x a)
    · exact absurd ⟨p,s.within K hK hp,a⟩ (s.left.free L hL x b)
    · obtain rfl := s.left.inj (s.within K hK hp) (s.within L hL hq) (a.trans b.symm)
      exact ⟨g p,Or.inr ⟨p,hp,rfl⟩,Or.inr ⟨p,hq,rfl⟩⟩
  obtain ⟨v,a,b⟩ := meet
  exact (dist_triangle y v y').trans (add_le_add (s.symm.small h hK hy a)
    (s.symm.small h hL b hy'))

/-- The pairs of points which lie in paired tiles. -/
def web (f g : Pair → ℂ) (T : Set (Set Pair)) : Set Pair :=
  {p | ∃ K ∈ T, f p ∈ sheet (f '' K) ∧ g p ∈ sheet (g '' K)}

lemma web_closed (s : Stage f g G R T) : IsClosed (web f g T) := by
  have e : web f g T = ⋃ K ∈ T, f ⁻¹' sheet (f '' K) ∩ g ⁻¹' sheet (g '' K) := by
    ext p; simp only [web,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage,exists_prop]
  rw [e]
  refine s.finite.isClosed_biUnion fun K hK => ?_
  rw [sheet_closure (s.shadow hK),sheet_closure (s.symm.shadow hK)]
  exact (isClosed_closure.preimage s.duo.left).inter (isClosed_closure.preimage s.duo.right)

lemma web_finer {R' : Set Pair} {T' : Set (Set Pair)} (s : Stage f g G R T)
    (s' : Stage f g G R' T') (h : Finer f g T T') : web f g T' ⊆ web f g T := by
  rintro p ⟨K,hK,a,b⟩
  obtain ⟨L,hL,c,d⟩ := h K hK
  refine ⟨L,hL,?_,?_⟩
  · rw [sheet_closure (s'.shadow hK)] at a
    rw [sheet_closure (s.shadow hL)]
    exact closure_mono c a
  · rw [sheet_closure (s'.symm.shadow hK)] at b
    rw [sheet_closure (s.symm.shadow hL)]
    exact closure_mono d b

lemma web_base (s : Stage f g G R T) : G ⊆ web f g T := by
  intro p hp
  have m : f p ∈ ⋃ K ∈ T, sheet (f '' K) := s.left.cover ▸ Or.inr ⟨p,hp,rfl⟩
  simp only [mem_iUnion] at m
  obtain ⟨K,hK,m⟩ := m
  rcases m with m | ⟨q,hq,e⟩
  · exact absurd ⟨p,Or.inl hp,rfl⟩ (s.left.free K hK _ m)
  · obtain rfl := s.left.inj (s.within K hK hq) (Or.inl hp) e
    exact ⟨K,hK,Or.inr ⟨q,hq,rfl⟩,Or.inr ⟨q,hq,rfl⟩⟩

lemma web_sub (s : Stage f g G R T) : web f g T ⊆ f ⁻¹' sheet (f '' G) :=
  fun _ ⟨_,hK,a,_⟩ => s.sub hK a

end

/-- A sequence of paired tilings with smaller and smaller tiles. -/
lemma tile_sequence {G : Set Pair} (h : Loop G) (i : InjOn Prod.fst G) (j : InjOn Prod.snd G)
    (disc : Prod.fst '' G = sphere (0:ℂ) 1) :
    ∃ R : ℕ → Set Pair, ∃ T : ℕ → Set (Set Pair), ∀ n,
      Stage Prod.fst Prod.snd G (R n) (T n) ∧ Finer Prod.fst Prod.snd (T n) (T (n+1)) ∧
      Small Prod.fst (1/(n+1:ℝ)) (T (n+1)) ∧ Small Prod.snd (1/(n+1:ℝ)) (T (n+1)) := by
  let S := {q : Set Pair × Set (Set Pair) // Stage Prod.fst Prod.snd G q.1 q.2}
  have step (n : ℕ) (q : S) : ∃ q' : S, Finer Prod.fst Prod.snd q.1.2 q'.1.2 ∧
      Small Prod.fst (1/(n+1:ℝ)) q'.1.2 ∧ Small Prod.snd (1/(n+1:ℝ)) q'.1.2 := by
    obtain ⟨R,T,s,a,b⟩ := small_tiles q.2 disc (ε := 1/(n+1:ℝ)) (by positivity)
    exact ⟨⟨(R,T),s⟩,a,fun K hK => (b K hK).1,fun K hK => (b K hK).2⟩
  choose next hnext using step
  let q : ℕ → S := fun n => Nat.rec ⟨(∅,{G}),start (Or.inl ⟨rfl,rfl⟩) h i j⟩ next n
  exact ⟨fun n => (q n).1.1,fun n => (q n).1.2,fun n => ⟨(q n).2,hnext n (q n)⟩⟩

/-- A Jordan curve with its inside is a disc, with the given boundary values. -/
theorem fill_curve {h : Circle → ℂ} (hc : Continuous h) (hi : Injective h) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' closedBall 0 1 = inside (range h) ∪ range h ∧ ∀ z : Circle, E z = h z := by
  classical
  have cc : Continuous fun z : Circle => (z:ℂ) :=
    continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)
  let G : Set Pair := range fun z : Circle => ((z:ℂ),h z)
  have lG : Loop G := loop_of_map (cc.prodMk hc) fun a b e => hi (congrArg Prod.snd e)
  have iG : InjOn Prod.fst G := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    rw [Circle.ext e]
  have jG : InjOn Prod.snd G := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    rw [hi e]
  have disc : Prod.fst '' G = sphere (0:ℂ) 1 := by
    rw [← range_comp]
    ext z
    rw [mem_sphere_zero_iff_norm]
    exact ⟨by rintro ⟨z,rfl⟩; exact z.norm_coe,
      fun e => ⟨⟨z,mem_sphere_zero_iff_norm.mpr e⟩,rfl⟩⟩
  have out : Prod.snd '' G = range h := (range_comp _ _).symm
  obtain ⟨R,T,hT⟩ := tile_sequence lG iG jG disc
  let W (n : ℕ) := web Prod.fst Prod.snd (T n)
  let M : Set Pair := ⋂ n, W n
  have sT (n) := (hT n).1
  have mono (n) : W (n+1) ⊆ W n := web_finer (sT n) (sT (n+1)) (hT n).2.1
  have lF := (sT 0).frame
  have lS := (sT 0).symm.frame
  have cW (n) : IsCompact (W n) := by
    refine ((sheet_compact lF).prod (sheet_compact lS)).of_isClosed_subset (web_closed (sT n)) ?_
    rintro p ⟨K,hK,a,b⟩
    exact ⟨(sT n).sub hK a,(sT n).symm.sub hK b⟩
  have cM : IsCompact M := (cW 0).of_isClosed_subset
    (isClosed_iInter fun n => (cW n).isClosed) (iInter_subset _ 0)
  have tiny {a : ℝ} (ha : ∀ n : ℕ, a ≤ 1/(n+1:ℝ)+1/(n+1:ℝ)) : a ≤ 0 := by
    have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have := ge_of_tendsto' (t.add t) ha
    simpa using this
  have iM : InjOn Prod.fst M := by
    intro p hp q hq e
    refine Prod.ext e (dist_le_zero.mp (tiny fun n => ?_))
    obtain ⟨K,hK,a,b⟩ := mem_iInter.mp hp (n+1)
    obtain ⟨L,hL,c,d⟩ := mem_iInter.mp hq (n+1)
    exact (sT (n+1)).close (hT n).2.2.2 hK hL a (e ▸ c) b d
  have jM : InjOn Prod.snd M := by
    intro p hp q hq e
    refine Prod.ext (dist_le_zero.mp (tiny fun n => ?_)) e
    obtain ⟨K,hK,a,b⟩ := mem_iInter.mp hp (n+1)
    obtain ⟨L,hL,c,d⟩ := mem_iInter.mp hq (n+1)
    exact (sT (n+1)).symm.close (hT n).2.2.1 hK hL b (e ▸ d) a c
  have onto {f g : Pair → ℂ} (fg : Duo f g) (all : ∀ n, Stage f g G (R n) (T n))
      (eW : ∀ n, W n = web f g (T n)) : f '' M = sheet (f '' G) := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact web_sub (all 0) (eW 0 ▸ mem_iInter.mp hp 0)
    · have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => W n ∩ f ⁻¹' {x}) (fun n => inter_subset_inter_left _ (mono n)) (fun n => by
          have m : x ∈ ⋃ K ∈ T n, sheet (f '' K) := (all n).left.cover ▸ hx
          simp only [mem_iUnion] at m
          obtain ⟨K,hK,m⟩ := m
          obtain ⟨y,hy⟩ := inside_nonempty ((all n).symm.shadow hK)
          obtain ⟨p,hp⟩ : ∃ p : Pair, f p = x ∧ g p = y := by
            rcases fg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact ⟨(x,y),rfl,rfl⟩
            · exact ⟨(y,x),rfl,rfl⟩
          exact ⟨p,eW n ▸ ⟨K,hK,hp.1.symm ▸ m,hp.2.symm ▸ Or.inl hy⟩,hp.1⟩)
        ((cW 0).inter_right (isClosed_singleton.preimage fg.left))
        (fun n => (cW n).isClosed.inter (isClosed_singleton.preimage fg.left))
      obtain ⟨p,hp⟩ := this
      have hp := mem_iInter.mp hp
      exact ⟨p,mem_iInter.mpr fun n => (hp n).1,(hp 0).2⟩
  have oF : Prod.fst '' M = closedBall (0:ℂ) 1 := by
    rw [onto (g := Prod.snd) (Or.inl ⟨rfl,rfl⟩) sT fun n => rfl,disc,sheet,circle_inside]
    exact ball_union_sphere
  have oS : Prod.snd '' M = inside (range h) ∪ range h := by
    rw [onto (g := Prod.fst) (Or.inr ⟨rfl,rfl⟩) (fun n => (sT n).symm) fun n => ?_,out,sheet]
    ext p
    exact exists_congr fun K => and_congr_right fun _ => and_comm
  letI := isCompact_iff_compactSpace.mp cM
  let φ : M → ℂ := fun p => p.1.1
  have hφ : IsClosedEmbedding φ := (by fun_prop : Continuous φ).isClosedEmbedding
    fun p q e => Subtype.ext (iM p.2 q.2 e)
  have rφ : range φ = closedBall 0 1 := by
    rw [← oF,image_eq_range]
  let e : M ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
  let E (z : ℂ) : ℂ := if k : z ∈ range φ then (e.symm ⟨z,k⟩).1.2 else 0
  have hE (p : M) : E p.1.1 = p.1.2 := by
    have k : p.1.1 ∈ range φ := ⟨p,rfl⟩
    have : e.symm ⟨p.1.1,k⟩ = p := e.symm_apply_eq.mpr (Subtype.ext rfl)
    simp only [E,dif_pos k,this]
  have lift {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : ∃ p : M, p.1.1 = z := by
    rw [← rφ] at hz; exact hz
  refine ⟨E,?_,?_,?_,fun z => ?_⟩
  · rw [← rφ,continuousOn_iff_continuous_restrict]
    have : (range φ).restrict E = fun z => (e.symm z).1.2 := by
      funext z
      simp only [restrict_apply,E,dif_pos z.2]
    rw [this]
    fun_prop
  · intro a ha b hb k
    obtain ⟨p,rfl⟩ := lift ha
    obtain ⟨q,rfl⟩ := lift hb
    rw [hE,hE] at k
    rw [jM p.2 q.2 k]
  · rw [← oS,← oF]
    ext y
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,(hE ⟨p,hp⟩).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,hE ⟨p,hp⟩⟩
  · exact hE ⟨((z:ℂ),h z),mem_iInter.mpr fun n => web_base (sT n) ⟨z,rfl⟩⟩

/-- The disc can be slid over itself, with the rim fixed, to bring any inner point to
the centre. -/
lemma slide {w : ℂ} (hw : ‖w‖ < 1) : ∃ ψ : ℂ → ℂ, Continuous ψ ∧ InjOn ψ (closedBall 0 1) ∧
    ψ '' closedBall 0 1 = closedBall 0 1 ∧ ψ 0 = w ∧ ∀ z : Circle, ψ z = z := by
  let ψ (z : ℂ) : ℂ := z+((1-‖z‖ : ℝ):ℂ)*w
  have bound {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : ψ z ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_real,Real.norm_of_nonneg (by linarith)]
    nlinarith
  refine ⟨ψ,by fun_prop,fun a _ b _ e => ?_,Subset.antisymm ?_ fun y hy => ?_,by simp [ψ],
    fun z => by simp [ψ]⟩
  · have k : a-b = ((‖a‖-‖b‖ : ℝ):ℂ)*w := by
      have : a+((1-‖a‖ : ℝ):ℂ)*w = b+((1-‖b‖ : ℝ):ℂ)*w := e
      push_cast at this ⊢
      linear_combination this
    have n := congrArg norm k
    rw [norm_mul,norm_real,Real.norm_eq_abs] at n
    have := abs_norm_sub_norm_le a b
    have z : ‖a-b‖ = 0 := by nlinarith [norm_nonneg (a-b),abs_nonneg (‖a‖-‖b‖),norm_nonneg w]
    exact sub_eq_zero.mp (norm_eq_zero.mp z)
  · rintro _ ⟨z,hz,rfl⟩
    exact bound hz
  · rw [mem_closedBall_zero_iff] at hy
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
      (f := fun s : ℝ => ‖y-((1-s : ℝ):ℂ)*w‖-s) (by fun_prop)
      (⟨by simpa using hy,by simp⟩ : (0:ℝ) ∈ Icc _ _)
    have e : ‖y-((1-s : ℝ):ℂ)*w‖ = s := by linarith
    refine ⟨y-((1-s : ℝ):ℂ)*w,by rw [mem_closedBall_zero_iff,e]; exact hs.2,?_⟩
    change y-((1-s : ℝ):ℂ)*w+((1-‖y-((1-s : ℝ):ℂ)*w‖ : ℝ):ℂ)*w = y
    rw [e]; ring

/-- The filling can be made to take the centre to a given inner point. -/
theorem fill_centred {h : Circle → ℂ} (hc : Continuous h) (hi : Injective h) {w : ℂ}
    (hw : w ∈ inside (range h)) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' closedBall 0 1 = inside (range h) ∪ range h ∧ (∀ z : Circle, E z = h z) ∧ E 0 = w := by
  obtain ⟨E,c,i,o,r⟩ := fill_curve hc hi
  obtain ⟨v,hv,ev⟩ : w ∈ E '' closedBall 0 1 := o ▸ Or.inl hw
  have v1 : ‖v‖ < 1 := by
    refine (mem_closedBall_zero_iff.mp hv).lt_of_ne fun k => hw.1 ?_
    exact ⟨⟨v,mem_sphere_zero_iff_norm.mpr k⟩,(r _).symm.trans ev⟩
  obtain ⟨ψ,c',i',o',z',r'⟩ := slide v1
  have m : MapsTo ψ (closedBall 0 1) (closedBall 0 1) := fun z hz => o' ▸ ⟨z,hz,rfl⟩
  refine ⟨E ∘ ψ,c.comp c'.continuousOn m,i.comp i' m,by rw [image_comp,o',o],fun z => ?_,?_⟩
  · rw [comp_apply,r',r]
  · rw [comp_apply,z',ev]

/-- An inversion about an inner point turns the outside into the inside. -/
lemma invert_inside {C : Set ℂ} (h : Loop C) {b : ℂ} (hb : b ∈ inside C)
    (h' : Loop ((fun z => (z-b)⁻¹) '' C)) :
    inside ((fun z => (z-b)⁻¹) '' C) = {w | w = 0 ∨ b+w⁻¹ ∈ outside C} := by
  have nb : ∀ z ∉ inside C, z-b ≠ 0 := fun z hz k => hz (sub_eq_zero.mp k ▸ hb)
  obtain ⟨r,r0,hr⟩ : ∃ r > 0, ∀ z ∈ inside C ∪ C, ‖z-b‖ ≤ r := by
    obtain ⟨r,hr⟩ := ((sheet_compact h).image (by fun_prop : Continuous fun z => z-b)).isBounded.exists_norm_le
    exact ⟨max r 1,by positivity,fun z hz => (hr _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨ρ,ρ0,hρ⟩ := Metric.isOpen_iff.mp (inside_open h) b hb
  let V : Set ℂ := {w | w = 0 ∨ b+w⁻¹ ∈ outside C}
  have far {w : ℂ} (hw : w ∈ ball (0:ℂ) r⁻¹) (w0 : w ≠ 0) : b+w⁻¹ ∈ outside C := by
    intro k
    have := hr _ k
    rw [add_sub_cancel_left,norm_inv] at this
    rw [mem_ball_zero_iff] at hw
    have p := norm_pos_iff.mpr w0
    have := (inv_le_comm₀ p r0).mp this
    linarith
  have cInv : ContinuousOn (fun w : ℂ => b+w⁻¹) {0}ᶜ :=
    continuousOn_const.add (continuousOn_inv₀)
  have sheetOpen {U : Set ℂ} (hU : IsOpen U) : IsOpen ({0}ᶜ ∩ (fun w : ℂ => b+w⁻¹) ⁻¹' U) :=
    cInv.isOpen_inter_preimage isClosed_singleton.isOpen_compl hU
  have back {z : ℂ} (hz : z ∉ inside C) : b+((z-b)⁻¹)⁻¹ = z := by rw [inv_inv]; ring
  have oV : IsOpen V := by
    have : V = ball 0 r⁻¹ ∪ ({0}ᶜ ∩ (fun w : ℂ => b+w⁻¹) ⁻¹' outside C) := by
      ext w
      constructor
      · rintro (rfl | k)
        · exact Or.inl (mem_ball_self (by positivity))
        · by_cases w0 : w = 0
          · exact Or.inl (w0 ▸ mem_ball_self (by positivity))
          · exact Or.inr ⟨w0,k⟩
      · rintro (k | k)
        · by_cases w0 : w = 0
          · exact Or.inl w0
          · exact Or.inr (far k w0)
        · exact Or.inr k.2
    exact this ▸ isOpen_ball.union (sheetOpen (outside_open h))
  let J : Set ℂ := (fun z => (z-b)⁻¹) '' outside C
  have offIn {z : ℂ} (hz : z ∈ outside C) : z ∉ inside C := fun k => hz (Or.inl k)
  have cJ : IsPreconnected J := by
    refine (outside_connected h).isPreconnected.image _ ?_
    exact ContinuousOn.inv₀ (by fun_prop) fun z hz => nb z (offIn hz)
  have JV : J ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact Or.inr (by rw [back (offIn hz)]; exact hz)
  have inJ {w : ℂ} (k : b+w⁻¹ ∈ outside C) : w ∈ J :=
    ⟨_,k,by change (b+w⁻¹-b)⁻¹ = w; rw [add_sub_cancel_left,inv_inv]⟩
  have VJ : V ⊆ closure J := by
    rintro w (rfl | k)
    · rw [Metric.mem_closure_iff]
      intro ε ε0
      let t : ℝ := min ε r⁻¹/2
      have t0 : 0 < t := by positivity
      have n : ‖(t:ℂ)‖ = t := by rw [norm_real,Real.norm_of_nonneg t0.le]
      have l : 0 < min ε r⁻¹ := by positivity
      refine ⟨t,inJ (far ?_ (ofReal_ne_zero.mpr t0.ne')),?_⟩
      · rw [mem_ball_zero_iff,n]
        have := min_le_right ε r⁻¹
        simp only [t]; linarith
      · rw [dist_zero_left,n]
        have := min_le_left ε r⁻¹
        simp only [t]; linarith
    · exact subset_closure (inJ k)
  refine inside_unique h' oV ⟨⟨0,Or.inl rfl⟩,cJ.subset_closure JV VJ⟩ ?_ ?_ ?_
  · refine isBounded_closedBall.subset (?_ : V ⊆ closedBall 0 ρ⁻¹)
    rintro w (rfl | k)
    · exact mem_closedBall_self (by positivity)
    rw [mem_closedBall_zero_iff]
    by_contra l
    have l := not_le.mp l
    have p : 0 < ‖w‖ := lt_trans (by positivity) l
    refine offIn k (hρ ?_)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_inv]
    exact (inv_lt_comm₀ p ρ0).mpr l
  · rintro _ hV ⟨z,hz,rfl⟩
    have nz : z ∉ inside C := fun k => k.1 hz
    rcases hV with k | k
    · exact inv_ne_zero (nb z nz) k
    · rw [back nz] at k
      exact k (Or.inr hz)
  · intro w hw
    rw [oV.frontier_eq] at hw
    have w0 : w ≠ 0 := fun k => hw.2 (Or.inl k)
    have m : b+w⁻¹ ∈ inside C ∪ C := not_not.mp fun k => hw.2 (Or.inr k)
    rcases m with m | m
    · obtain ⟨v,hv,k⟩ := mem_closure_iff.mp hw.1 _ (sheetOpen (inside_open h)) ⟨w0,m⟩
      rcases k with k | k
      · exact absurd k hv.1
      · exact absurd hv.2 (offIn k)
    · exact ⟨_,m,by change (b+w⁻¹-b)⁻¹ = w; rw [add_sub_cancel_left,inv_inv]⟩

/-- The Schoenflies extension, which takes the open disc to the inside. -/
theorem schoenflies {h : Circle → ℂ} (hc : Continuous h) (hi : Injective h) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z : Circle, F z = h z) ∧ F '' ball 0 1 = inside (range h) := by
  classical
  have lC : Loop (range h) := loop_of_map hc hi
  obtain ⟨b,hb⟩ := inside_nonempty lC
  have nb (z : Circle) : h z-b ≠ 0 := fun k => hb.1 ⟨z,sub_eq_zero.mp k⟩
  let h' : Circle → ℂ := fun z => (h z⁻¹-b)⁻¹
  have hc' : Continuous h' := Continuous.inv₀ (by fun_prop) fun z => nb z⁻¹
  have hi' : Injective h' := fun x y e =>
    inv_injective (hi (sub_left_injective (inv_injective e)))
  have rh : range h' = (fun z => (z-b)⁻¹) '' range h := by
    rw [← range_comp]
    exact (inv_surjective (G := Circle)).range_comp ((fun z => (z-b)⁻¹) ∘ h)
  have V := invert_inside lC hb (rh ▸ loop_of_map hc' hi')
  rw [← rh] at V
  obtain ⟨E,cE,iE,oE,rE⟩ := fill_curve hc hi
  obtain ⟨D,cD,iD,oD,rD,zD⟩ := fill_centred hc' hi' (w := 0) (V ▸ Or.inl rfl)
  have small {z : ℂ} (hz : 1 ≤ ‖z‖) : z⁻¹ ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,norm_inv]; exact inv_le_one_of_one_le₀ hz
  have pos {z : ℂ} (hz : 1 ≤ ‖z‖) : z ≠ 0 := by rintro rfl; norm_num at hz
  have D0 {z : ℂ} (hz : 1 ≤ ‖z‖) : D z⁻¹ ≠ 0 := fun k => inv_ne_zero (pos hz)
    (iD (small hz) (mem_closedBall_self zero_le_one) (k.trans zD.symm))
  let O (z : ℂ) : ℂ := b+(D z⁻¹)⁻¹
  have cO : ContinuousOn O {z | 1 ≤ ‖z‖} := by
    refine continuousOn_const.add (ContinuousOn.inv₀ (cD.comp ?_ fun z hz => small hz)
      fun z hz => D0 hz)
    exact continuousOn_id.inv₀ fun z hz => pos hz
  have rO (z : Circle) : O z = h z := by
    have : ((z:ℂ))⁻¹ = (z⁻¹ : Circle) := (Circle.coe_inv z).symm
    simp only [O]
    rw [this,rD]
    simp [h']
  have outO {z : ℂ} (hz : 1 < ‖z‖) : O z ∈ outside (range h) := by
    have m : D z⁻¹ ∈ inside (range h') ∪ range h' := oD ▸ ⟨_,small hz.le,rfl⟩
    rcases m with m | ⟨y,hy⟩
    · rw [V] at m
      exact m.resolve_left (D0 hz.le)
    · have := iD (sphere_subset_closedBall y.2) (small hz.le) ((rD y).trans hy)
      have := congrArg norm this
      rw [Circle.norm_coe,norm_inv] at this
      exact absurd (inv_eq_one.mp this.symm) hz.ne'
  let F (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then E z else O z
  have Fin {z : ℂ} (hz : ‖z‖ ≤ 1) : F z = E z := if_pos hz
  have Fout {z : ℂ} (hz : 1 ≤ ‖z‖) : F z = O z := by
    rcases hz.eq_or_lt with e | l
    · rw [Fin e.ge]
      have := rE ⟨z,mem_sphere_zero_iff_norm.mpr e.symm⟩
      exact this.trans (rO ⟨z,mem_sphere_zero_iff_norm.mpr e.symm⟩).symm
    · exact if_neg (not_le.mpr l)
  have cF : Continuous F := by
    have h1 : ContinuousOn F (closedBall 0 1) := cE.congr fun z hz =>
      Fin (mem_closedBall_zero_iff.mp hz)
    have h2 : ContinuousOn F {z | 1 ≤ ‖z‖} := cO.congr fun z hz => Fout hz
    have := h1.union_of_isClosed h2 isClosed_closedBall (isClosed_le continuous_const continuous_norm)
    rw [show closedBall (0:ℂ) 1 ∪ {z | 1 ≤ ‖z‖} = univ from eq_univ_of_forall fun z =>
      (le_total ‖z‖ 1).imp mem_closedBall_zero_iff.mpr id] at this
    exact continuousOn_univ.mp this
  have inF {z : ℂ} (hz : ‖z‖ ≤ 1) : F z ∈ inside (range h) ∪ range h :=
    oE ▸ ⟨z,mem_closedBall_zero_iff.mpr hz,(Fin hz).symm⟩
  have outF {z : ℂ} (hz : 1 < ‖z‖) : F z ∈ outside (range h) := Fout hz.le ▸ outO hz
  have iF : Injective F := by
    intro x y e
    rcases le_or_gt ‖x‖ 1 with a | a <;> rcases le_or_gt ‖y‖ 1 with c | c
    · rw [Fin a,Fin c] at e
      exact iE (mem_closedBall_zero_iff.mpr a) (mem_closedBall_zero_iff.mpr c) e
    · exact absurd (e ▸ inF a) (outF c)
    · exact absurd (e.symm ▸ inF c) (outF a)
    · rw [Fout a.le,Fout c.le] at e
      exact inv_injective (iD (small a.le) (small c.le) (inv_injective (add_left_cancel e)))
  have sF : Surjective F := by
    intro y
    by_cases hy : y ∈ inside (range h) ∪ range h
    · rw [← oE] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z,Fin (mem_closedBall_zero_iff.mp hz)⟩
    · have yb : y-b ≠ 0 := fun k => hy (Or.inl (sub_eq_zero.mp k ▸ hb))
      have m : (y-b)⁻¹ ∈ inside (range h') := by
        rw [V]
        refine Or.inr ?_
        rw [inv_inv,add_sub_cancel]
        exact hy
      obtain ⟨u,hu,e⟩ : (y-b)⁻¹ ∈ D '' closedBall 0 1 := oD ▸ Or.inl m
      have u0 : u ≠ 0 := by
        rintro rfl
        exact inv_ne_zero yb (e.symm.trans zD)
      have n : 1 ≤ ‖u⁻¹‖ := by
        rw [norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr u0)).mpr (mem_closedBall_zero_iff.mp hu)
      refine ⟨u⁻¹,?_⟩
      rw [Fout n]
      simp only [O]
      rw [inv_inv,e,inv_inv]
      ring
  have pF : Tendsto F (cobounded ℂ) (cobounded ℂ) := by
    have inv0 : Tendsto (fun z : ℂ => D z⁻¹) (cobounded ℂ) (𝓝 0) := by
      have : ContinuousAt D 0 := cD.continuousAt (closedBall_mem_nhds _ one_pos)
      have t : Tendsto D (𝓝 0) (𝓝 0) := by
        have := this.tendsto
        rwa [zD] at this
      exact t.comp tendsto_inv₀_cobounded
    have big : ∀ᶠ z : ℂ in cobounded ℂ, 1 ≤ ‖z‖ :=
      (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1
    have t : Tendsto (fun z : ℂ => (D z⁻¹)⁻¹) (cobounded ℂ) (cobounded ℂ) :=
      tendsto_inv₀_nhdsNE_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨inv0,big.mono fun z hz => D0 hz⟩)
    rw [← tendsto_norm_atTop_iff_cobounded] at t ⊢
    refine tendsto_atTop_mono' _ (big.mono fun z hz => ?_) (tendsto_atTop_add_const_right _ (-‖b‖) t)
    change ‖(D z⁻¹)⁻¹‖+-‖b‖ ≤ ‖F z‖
    rw [Fout hz]
    change _ ≤ ‖b+(D z⁻¹)⁻¹‖
    have := norm_sub_le (b+(D z⁻¹)⁻¹) b
    rw [add_sub_cancel_left] at this
    linarith
  have closed : IsClosedMap F := by
    rw [Metric.cobounded_eq_cocompact] at pF
    exact (isProperMap_iff_tendsto_cocompact.mpr ⟨cF,pF⟩).isClosedMap
  let H : ℂ ≃ₜ ℂ := (Equiv.ofBijective F ⟨iF,sF⟩).toHomeomorphOfContinuousClosed cF closed
  have hr (z : Circle) : F z = h z := (Fin z.norm_coe.le).trans (rE z)
  refine ⟨H,hr,?_⟩
  change F '' ball 0 1 = _
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z,hz,rfl⟩
    have hz := mem_ball_zero_iff.mp hz
    refine (inF hz.le).resolve_right ?_
    rintro ⟨x,hx⟩
    have := congrArg norm (iF ((hr x).trans hx))
    rw [Circle.norm_coe] at this
    exact hz.ne this.symm
  · obtain ⟨z,rfl⟩ := sF y
    refine ⟨z,mem_ball_zero_iff.mpr ?_,rfl⟩
    by_contra l
    rcases (not_lt.mp l).eq_or_lt with e | l
    · exact hy.1 ⟨⟨z,mem_sphere_zero_iff_norm.mpr e.symm⟩,(hr _).symm⟩
    · exact outF l (Or.inl hy)

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric

/-- **Schoenflies.** A homeomorphism of the circle onto a Jordan curve extends to one of
the whole plane. -/
theorem theorem_10_16 {C : Set ℂ} (f : Circle ≃ₜ C) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z : Circle, F z = f z := by
  obtain ⟨F,h,_⟩ := Tiling.schoenflies (continuous_subtype_val.comp f.continuous)
    (Subtype.val_injective.comp f.injective)
  exact ⟨F,h⟩
abbrev SchoenfliesExtension := @theorem_10_16

/-- The two closed sides of a Jordan curve are a disc and the outside of an open disc. -/
theorem p217_l05_curves {C : Set ℂ} (f : Circle ≃ₜ C) :
    ∃ A B, separates C A B ∧ Nonempty (↥(B ∪ C) ≃ₜ Chapter01.Disc) ∧
      Nonempty (↥(A ∪ C) ≃ₜ ↥((ball (0:ℂ) 1)ᶜ)) := by
  obtain ⟨F,h⟩ := theorem_10_16 f
  refine p217_l05 F (Subset.antisymm ?_ fun y hy => ?_)
  · rintro _ ⟨z,hz,rfl⟩
    exact h ⟨z,hz⟩ ▸ (f _).2
  · obtain ⟨z,hz⟩ := f.surjective ⟨y,hy⟩
    exact ⟨z,mem_sphere_zero_iff_norm.mpr z.norm_coe,(h z).trans (congrArg Subtype.val hz)⟩

end Kinsey.TopologyOfSurfaces.Chapter10

namespace Kinsey.TopologyOfSurfaces.Chapter11

/-- A Jordan curve bounds a region which, together with the curve, is a disc. -/
theorem p230_l27 {C : Set ℂ} (f : Circle ≃ₜ C) :
    ∃ A B, Chapter10.separates C A B ∧ Nonempty (↥(B ∪ C) ≃ₜ Chapter01.Disc) := by
  obtain ⟨A,B,s,d,_⟩ := Chapter10.p217_l05_curves f
  exact ⟨A,B,s,d⟩
abbrev JordanCurvesEncloseDiscs := @p230_l27

end Kinsey.TopologyOfSurfaces.Chapter11
