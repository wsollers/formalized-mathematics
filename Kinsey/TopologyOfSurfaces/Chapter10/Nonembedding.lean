import Kinsey.TopologyOfSurfaces.Chapter10.TwistedBands
import Kinsey.TopologyOfSurfaces.Chapter07.Bottle

/-! The Klein bottle and the projective plane do not embed in real three-space. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10.Removal
open Set unitInterval Topology Finsupp Real Chapter09.Small Chapter09.SingularPaths Chapter09.Tuples Mixes
open Chapter02 Chapter03
noncomputable section
variable {X : Type*} [TopologicalSpace X]

section Halving
variable {A : Set X}

lemma near_equiv (A : Set X) : Equivalence fun x y => x = y ∨ JoinedIn A x y where
  refl _ := Or.inl rfl
  symm h := h.elim (fun e => Or.inl e.symm) fun j => Or.inr j.symm
  trans h k := by
    rcases h with rfl | h
    · exact k
    · rcases k with rfl | k
      · exact Or.inr h
      · exact Or.inr (h.trans k)
/-- One chosen point in each path component. -/
def base (A : Set X) (x : X) : X := (Quotient.mk ⟨_,near_equiv A⟩ x).out
lemma base_near (x : X) : base A x = x ∨ JoinedIn A (base A x) x :=
  Quotient.exact (s := ⟨_,near_equiv A⟩) (Quotient.out_eq (Quotient.mk ⟨_,near_equiv A⟩ x))
lemma base_same {x y : X} (h : JoinedIn A x y) : base A x = base A y :=
  congrArg Quotient.out (Quotient.sound (s := ⟨_,near_equiv A⟩) (Or.inr h))
/-- Points are moved to the chosen ones. -/
def settle (A : Set X) : Ch ℤ 0 X →ₗ[ℤ] Ch ℤ 0 X := lin fun f => pt ℤ (base A (f (corner 0)))
lemma settle_pt (p : X) : settle A (pt ℤ p) = pt ℤ (base A p) := lin_one _ _

lemma settle_bounds {c : Ch ℤ 0 X} (h : c ∈ Bounds ℤ A 0) : settle A c = 0 := by
  obtain ⟨e,he,rfl⟩ := h
  have k := map_mem (settle A ∘ₗ bd) (N := ⊥) (fun f hf => ?_) he
  · exact (Submodule.mem_bot ℤ).mp k
  · rw [Submodule.mem_bot,LinearMap.comp_apply,bd_one,Chapter09.Small.side,Fin.sum_univ_two,is_pt,is_pt,map_add,
      map_smul,map_smul,settle_pt,settle_pt]
    have path : IsPathConnected (range f) := by
      have := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_stdSimplex ℝ (Fin 2)).isPathConnected ⟨_,(corner (n := 1) 0).2⟩)
      exact isPathConnected_range f.continuous
    have j := (path.joinedIn _ (mem_range_self (pick 0 (corner 0))) _
      (mem_range_self (pick 1 (corner 0)))).mono (range_subset_iff.mpr hf)
    have e : base A ((f.comp (pick 0)) (corner 0)) = base A ((f.comp (pick 1)) (corner 0)) := base_same j
    rw [e]
    simp
lemma settle_near {z : Ch ℤ 0 X} (h : z ∈ On ℤ A 0) : z - settle A z ∈ Bounds ℤ A 0 := by
  refine map_mem (LinearMap.id - settle A) (fun f hf => ?_) h
  rw [LinearMap.sub_apply,LinearMap.id_apply,is_pt,settle_pt]
  rcases base_near (A := A) (f (corner 0)) with e | j
  · rw [e,sub_self]; exact Submodule.zero_mem _
  · exact joined_bounds j

/-- Degree zero has no torsion. -/
lemma halve_points {z : Ch ℤ 0 X} (h : z ∈ On ℤ A 0) (k : (2:ℤ) • z ∈ Bounds ℤ A 0) : z ∈ Bounds ℤ A 0 := by
  have l := settle_bounds k
  rw [map_smul] at l
  have m : settle A z = 0 := (smul_eq_zero.mp l).resolve_left two_ne_zero
  have n := settle_near h
  rwa [m,sub_zero] at n
end Halving

/-- A band and another closed set cannot meet exactly in the rim if both halve, and the rim is a knot. -/
theorem band_blocked {M N J : Set X} (hM : IsClosed M) (hN : IsClosed N) (meet : M ∩ N = J)
    (half : ∀ z ∈ Cyc ℤ Mᶜ 1, ∃ y ∈ Cyc ℤ Jᶜ 1, z - (2:ℤ) • y ∈ Bounds ℤ Jᶜ 1)
    (half' : ∀ z ∈ Cyc ℤ Nᶜ 1, ∃ y ∈ Cyc ℤ Jᶜ 1, z - (2:ℤ) • y ∈ Bounds ℤ Jᶜ 1)
    (dbl : ∀ y ∈ Cyc ℤ Jᶜ 1, ∃ z ∈ Cyc ℤ Mᶜ 1, z - (2:ℤ) • y ∈ Bounds ℤ Jᶜ 1)
    (one : OneClass ℤ Jᶜ 1) : False := by
  obtain ⟨g,hg,gen,free⟩ := one
  obtain ⟨z,hz,kz⟩ := dbl g hg
  have e : Mᶜ ∪ Nᶜ = Jᶜ := by rw [← compl_inter,meet]
  obtain ⟨a,ha,b,hb,same,cy,k⟩ := parts hM.isOpen_compl hN.isOpen_compl (e.symm ▸ hg)
  rw [e] at k
  have l := glue hM.isOpen_compl hN.isOpen_compl (Submodule.sub_mem _ (Submodule.smul_mem _ (2:ℤ) ha) hz.1)
    (Submodule.smul_mem _ (2:ℤ) hb) (by rw [bd_sub,bd_smul,bd_smul,cyc_bd hz,sub_zero,same]) (by
      rw [e]
      have t := Submodule.add_mem _ (Submodule.smul_mem _ (2:ℤ) k) kz
      have t' := Submodule.neg_mem _ t
      rwa [show -((2:ℤ) • (g - (a-b)) + (z - (2:ℤ) • g)) = (2:ℤ) • a - z - (2:ℤ) • b by
        rw [smul_sub,smul_sub]; abel] at t')
  rw [bd_sub,bd_smul,cyc_bd hz,sub_zero] at l
  obtain ⟨w,hw,kw⟩ := halve_points (cyc_on cy) l
  have hw' : w ∈ On ℤ Mᶜ 1 ⊓ On ℤ Nᶜ 1 := by rw [← on_inter]; exact hw
  obtain ⟨y,hy,ky⟩ := half (a-w) ⟨Submodule.sub_mem _ ha hw'.1,by
    change bd _ = 0; rw [bd_sub,kw,sub_self]⟩
  obtain ⟨y',hy',ky'⟩ := half' (b-w) ⟨Submodule.sub_mem _ hb hw'.2,by
    change bd _ = 0; rw [bd_sub,kw,same,sub_self]⟩
  obtain ⟨m,km⟩ := gen _ (Submodule.sub_mem _ hy hy')
  have s := Submodule.add_mem _ (Submodule.add_mem _ k (Submodule.sub_mem _ ky ky'))
    (Submodule.smul_mem _ (2:ℤ) km)
  have f := free (1-2*m) (by
    rwa [show g - (a-b) + (a-w - (2:ℤ)•y - (b-w - (2:ℤ)•y')) + (2:ℤ) • (y - y' - m•g) = (1-2*m) • g by
      rw [smul_sub,smul_sub,smul_smul,sub_smul,one_smul]; abel] at s)
  omega

namespace Strip
variable [T2Space X] {b : I × I → X} (h : Strip b) (point : ∀ p : X, Acyclic ℤ ({p}ᶜ : Set X))
include h point

lemma loops : (∀ z ∈ Cyc ℤ (range b)ᶜ 1, ∃ y ∈ Cyc ℤ (b '' {p | p.2 = 1 ∨ p.2 = 0})ᶜ 1,
      z - (2:ℤ) • y ∈ Bounds ℤ (b '' {p | p.2 = 1 ∨ p.2 = 0})ᶜ 1) ∧
    ∀ y ∈ Cyc ℤ (b '' {p | p.2 = 1 ∨ p.2 = 0})ᶜ 1, ∃ z ∈ Cyc ℤ (range b)ᶜ 1,
      z - (2:ℤ) • y ∈ Bounds ℤ (b '' {p | p.2 = 1 ∨ p.2 = 0})ᶜ 1 := by
  have L := h.layout (R := ℤ) point
  have e : (b '' {p | p.1.1 ≤ 1/2})ᶜ ∩ (b '' {p | 1/2 ≤ p.1.1})ᶜ = (range b)ᶜ := by
    rw [← compl_union,← image_union,← image_univ]
    congr 2
    exact eq_univ_of_forall fun p => (le_total p.1.1 (1/2)).imp id id
  have f : (b '' {p | p.2 = 1})ᶜ ∩ (b '' {p | p.2 = 0})ᶜ = (b '' {p | p.2 = 1 ∨ p.2 = 0})ᶜ := by
    rw [← compl_union,← image_union]; rfl
  have k := fun z => L.halve (z := z)
  have l := fun y => L.double (y := y)
  rw [e,f] at k l
  exact ⟨fun z hz => k z hz,fun y hy => l y hy⟩
end Strip

/-- The plane as a coordinate space. -/
def flat : ℂ ≃ₗᵢ[ℝ] Point 2 := Complex.orthonormalBasisOneI.repr
lemma circle_class {g : Circle → Skin 4} (hc : Continuous g) (hi : Function.Injective g) :
    OneClass ℤ (range g)ᶜ 1 := by
  let r (x : Skin 2) : Circle := ⟨flat.symm x.1,mem_sphere_zero_iff_norm.mpr
    ((flat.symm.norm_map _).trans (unit x))⟩
  have rc : Continuous r := (flat.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ri : Function.Injective r := fun x y e =>
    Subtype.ext (flat.symm.injective (congrArg Subtype.val e))
  have rs : Function.Surjective r := fun z => ⟨⟨flat z,mem_sphere_zero_iff_norm.mpr
    ((flat.norm_map _).trans (Circle.norm_coe z))⟩,Circle.ext (flat.symm_apply_apply _)⟩
  have k := removed_sphere (R := ℤ) 1 2 (hc.comp rc) (hi.comp ri)
  rwa [range_comp,rs.range_eq,image_univ] at k

lemma turn_eq {a b : ℝ} : Circle.exp (π*a) = Circle.exp (π*b) ↔ ∃ m : ℤ, a = b + 2*m := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => mul_left_cancel₀ pi_ne_zero (h.trans (by ring)),fun h => ?_⟩
  rw [h]; ring
lemma turn_neg (a : ℝ) : -Circle.exp (π*a) = Circle.exp (π*(a+1)) := by
  apply Circle.ext
  rw [mul_add,mul_one,Circle.exp_add,Circle.coe_mul,Circle.coe_neg,Circle.coe_exp π,Complex.exp_pi_mul_I]
  ring
lemma turn_inj {s t : I} (h : Circle.exp (π*s.1) = Circle.exp (π*t.1)) : s = t := by
  obtain ⟨m,hm⟩ := turn_eq.mp h
  have a : (m:ℝ) < 1 := by linarith [s.2.2,t.2.1]
  have b : (-1:ℝ) < m := by linarith [s.2.1,t.2.2]
  have a' : m < 1 := by exact_mod_cast a
  have b' : -1 < m := by exact_mod_cast b
  obtain rfl : m = 0 := by omega
  exact Subtype.ext (by simpa using hm)
lemma turn_opposite {s t : I} (h : Circle.exp (π*s.1) = -Circle.exp (π*t.1)) :
    s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  rw [turn_neg] at h
  obtain ⟨m,hm⟩ := turn_eq.mp h
  have a : (m:ℝ) < 1 := by linarith [s.2.2,t.2.1]
  have b : (-2:ℝ) < m := by linarith [s.2.1,t.2.2]
  have a' : m < 1 := by exact_mod_cast a
  have b' : -2 < m := by exact_mod_cast b
  obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
  · push_cast at hm
    exact Or.inr ⟨Subtype.ext (le_antisymm s.2.2 (by change (1:ℝ) ≤ s.1; linarith [t.2.1])),
      Subtype.ext (le_antisymm (by change t.1 ≤ (0:ℝ); linarith [s.2.2]) t.2.1)⟩
  · push_cast at hm
    exact Or.inl ⟨Subtype.ext (le_antisymm (by change s.1 ≤ (0:ℝ); linarith [t.2.2]) s.2.1),
      Subtype.ext (le_antisymm t.2.2 (by change (1:ℝ) ≤ t.1; linarith [s.2.1]))⟩
lemma half_turn (z : Circle) : ∃ t : I, Circle.exp (π*t.1) = z ∨ -Circle.exp (π*t.1) = z := by
  have p := pi_pos
  have a := Complex.neg_pi_lt_arg z
  have b := Complex.arg_le_pi z
  rcases le_total 0 (Complex.arg z) with c | c
  · refine ⟨⟨Complex.arg z/π,by positivity,(div_le_one p).mpr b⟩,Or.inl ?_⟩
    change Circle.exp (π*(Complex.arg z/π)) = z
    rw [mul_div_cancel₀ _ p.ne',Circle.exp_arg]
  · refine ⟨⟨Complex.arg z/π+1,?_,?_⟩,Or.inr ?_⟩
    · have : -1 ≤ Complex.arg z/π := by rw [le_div_iff₀ p]; linarith
      linarith
    · have : Complex.arg z/π ≤ 0 := div_nonpos_of_nonpos_of_nonneg c p.le
      linarith
    · change -Circle.exp (π*(Complex.arg z/π+1)) = z
      rw [turn_neg,show π*(Complex.arg z/π+1+1) = Complex.arg z + 2*π by field_simp; ring,
        Circle.exp_add_two_pi,Circle.exp_arg]

section Bottle
variable {F : Torus → Skin 4} (hc : Continuous F)
  (hf : ∀ x y, F x = F y ↔ x = y ∨ x = Chapter07.glide y)

/-- Half of the Klein bottle: the second circle coordinate stays in a half circle. -/
def halfBottle (F : Torus → Skin 4) (c : ℝ) (p : I × I) : Skin 4 :=
  F (Circle.exp (π*p.1.1),Circle.exp (π*(p.2.1+c)))

include hc hf
lemma half_strip {c : ℝ} (c2 : c = 1/2 ∨ c = -1/2) : Strip (halfBottle F c) := by
  refine ⟨hc.comp (by fun_prop),fun s => (hf _ _).mpr (Or.inr ?_),fun p q e => ?_⟩
  · refine Prod.ext ?_ ?_
    · change Circle.exp (π*(1:ℝ)) = -Circle.exp (π*(0:ℝ))
      rw [turn_neg,zero_add]
    · change Circle.exp (π*(s.1+c)) = (Circle.exp (π*(1-s.1+c)))⁻¹
      rw [← Circle.exp_neg,← mul_neg,turn_eq]
      rcases c2 with rfl | rfl
      · exact ⟨1,by push_cast; ring⟩
      · exact ⟨0,by push_cast; ring⟩
  · rcases (hf _ _).mp e with k | k
    · left
      refine Prod.ext (turn_inj (congrArg Prod.fst k)) (Subtype.ext ?_)
      obtain ⟨m,hm⟩ := turn_eq.mp (congrArg Prod.snd k)
      have a : (m:ℝ) < 1 := by linarith [p.2.2.2,q.2.2.1]
      have b : (-1:ℝ) < m := by linarith [p.2.2.1,q.2.2.2]
      have a' : m < 1 := by exact_mod_cast a
      have b' : -1 < m := by exact_mod_cast b
      obtain rfl : m = 0 := by omega
      simpa using hm
    · refine Or.inr ⟨turn_opposite (congrArg Prod.fst k),Subtype.ext ?_⟩
      change q.2.1 = 1 - p.2.1
      have l : Circle.exp (π*(p.2.1+c)) = (Circle.exp (π*(q.2.1+c)))⁻¹ := congrArg Prod.snd k
      rw [← Circle.exp_neg,← mul_neg,turn_eq] at l
      obtain ⟨m,hm⟩ := l
      rcases c2 with rfl | rfl
      · have a : (m:ℝ) < 2 := by linarith [p.2.2.2,q.2.2.2]
        have b : (0:ℝ) < m := by linarith [p.2.2.1,q.2.2.1]
        have a' : m < 2 := by exact_mod_cast a
        have b' : 0 < m := by exact_mod_cast b
        obtain rfl : m = 1 := by omega
        push_cast at hm; linarith
      · have a : (m:ℝ) < 1 := by linarith [p.2.2.2,q.2.2.2]
        have b : (-1:ℝ) < m := by linarith [p.2.2.1,q.2.2.1]
        have a' : m < 1 := by exact_mod_cast a
        have b' : -1 < m := by exact_mod_cast b
        obtain rfl : m = 0 := by omega
        push_cast at hm; linarith

theorem no_bottle : False := by
  let b := halfBottle F (1/2)
  let b' := halfBottle F (-1/2)
  have hb : Strip b := half_strip hc hf (Or.inl rfl)
  have hb' : Strip b' := half_strip hc hf (Or.inr rfl)
  have top (t : I) : b (t,0) = b' (t,1) := by
    change F (_,Circle.exp (π*((0:ℝ)+1/2))) = F (_,Circle.exp (π*((1:ℝ)+-1/2)))
    norm_num
  have bottom (t : I) : b (t,1) = b' (t,0) := by
    change F (Circle.exp (π*t.1),Circle.exp (π*((1:ℝ)+1/2))) =
      F (Circle.exp (π*t.1),Circle.exp (π*((0:ℝ)+-1/2)))
    rw [turn_eq (a := 1+1/2) (b := 0+-1/2) |>.mpr ⟨1,by push_cast; ring⟩]
  have rim : b '' {p | p.2 = 1 ∨ p.2 = 0} = b' '' {p | p.2 = 1 ∨ p.2 = 0} := by
    ext x
    constructor
    · rintro ⟨⟨t,s⟩,k | k,rfl⟩
      · obtain rfl : s = 1 := k
        exact ⟨(t,0),Or.inr rfl,(bottom t).symm⟩
      · obtain rfl : s = 0 := k
        exact ⟨(t,1),Or.inl rfl,(top t).symm⟩
    · rintro ⟨⟨t,s⟩,k | k,rfl⟩
      · obtain rfl : s = 1 := k
        exact ⟨(t,0),Or.inr rfl,top t⟩
      · obtain rfl : s = 0 := k
        exact ⟨(t,1),Or.inl rfl,bottom t⟩
  have meet : range b ∩ range b' = b '' {p | p.2 = 1 ∨ p.2 = 0} := by
    refine Subset.antisymm ?_ (subset_inter (image_subset_range _ _) (rim ▸ image_subset_range _ _))
    rintro _ ⟨⟨p,rfl⟩,q,e⟩
    refine ⟨p,?_,rfl⟩
    have ends : p.2.1 = 1 ∨ p.2.1 = 0 := by
      rcases (hf _ _).mp e with k | k
      · obtain ⟨m,hm⟩ := turn_eq.mp (congrArg Prod.snd k)
        have a : (m:ℝ) < 1 := by linarith [q.2.2.2,p.2.2.1]
        have b : (-2:ℝ) < m := by linarith [q.2.2.1,p.2.2.2]
        have a' : m < 1 := by exact_mod_cast a
        have b' : -2 < m := by exact_mod_cast b
        obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
        · right; push_cast at hm; linarith [q.2.2.2,p.2.2.1]
        · left; push_cast at hm; linarith [q.2.2.1,p.2.2.2]
      · have l : Circle.exp (π*(q.2.1+-1/2)) = (Circle.exp (π*(p.2.1+1/2)))⁻¹ := congrArg Prod.snd k
        rw [← Circle.exp_neg,← mul_neg,turn_eq] at l
        obtain ⟨m,hm⟩ := l
        have a : (m:ℝ) < 2 := by linarith [q.2.2.2,p.2.2.2]
        have b : (-1:ℝ) < m := by linarith [q.2.2.1,p.2.2.1]
        have a' : m < 2 := by exact_mod_cast a
        have b' : -1 < m := by exact_mod_cast b
        obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
        · right; push_cast at hm; linarith [q.2.2.1,p.2.2.1]
        · left; push_cast at hm; linarith [q.2.2.2,p.2.2.2]
    exact ends.imp (fun e => Subtype.ext e) fun e => Subtype.ext e
  let g (z : Circle) : Skin 4 := F (z,Circle.exp (π*(1/2)))
  have gc : Continuous g := hc.comp (by fun_prop)
  have gi : Function.Injective g := fun z w e => by
    rcases (hf _ _).mp e with k | k
    · exact congrArg Prod.fst k
    · have l : Circle.exp (π*(1/2)) = (Circle.exp (π*(1/2)))⁻¹ := congrArg Prod.snd k
      rw [← Circle.exp_neg,← mul_neg,turn_eq] at l
      obtain ⟨m,hm⟩ := l
      have : (1:ℝ) = (2*m:ℤ) := by push_cast; linarith
      have : (1:ℤ) = 2*m := by exact_mod_cast this
      omega
  have gr : range g = b '' {p | p.2 = 1 ∨ p.2 = 0} := by
    have low (t : I) : b (t,0) = g (Circle.exp (π*t.1)) := by
      change F (_,Circle.exp (π*((0:ℝ)+1/2))) = _
      rw [zero_add]
    have high (t : I) : b (t,1) = g (-Circle.exp (π*t.1)) := by
      refine (hf _ _).mpr (Or.inr (Prod.ext (neg_neg _).symm ?_))
      change Circle.exp (π*((1:ℝ)+1/2)) = (Circle.exp (π*(1/2)))⁻¹
      rw [← Circle.exp_neg,← mul_neg,turn_eq]
      exact ⟨1,by push_cast; ring⟩
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl | rfl⟩ := half_turn z
      · exact ⟨(t,0),Or.inr rfl,low t⟩
      · exact ⟨(t,1),Or.inl rfl,high t⟩
    · rintro ⟨⟨t,s⟩,k | k,rfl⟩
      · obtain rfl : s = 1 := k
        exact ⟨_,(high t).symm⟩
      · obtain rfl : s = 0 := k
        exact ⟨_,(low t).symm⟩
  have l := hb.loops fun p => acyclic_point p
  have l' := hb'.loops fun p => acyclic_point p
  rw [← rim] at l'
  exact band_blocked (isCompact_range hb.cont).isClosed (isCompact_range hb'.cont).isClosed meet l.1 l'.1 l.2
    (gr ▸ circle_class gc gi)
end Bottle

section Plane
variable {F : Chapter07.Sky → Skin 4} (hc : Continuous F)
  (hf : ∀ x y, F x = F y ↔ x = y ∨ x = Chapter07.anti y)

/-- The point of the sphere at a given height over a point of the plane. -/
def place (z : ℂ) (h : ℝ) (e : Complex.normSq z + h^2 = 1) : Chapter07.Sky := ⟨(z,h),e⟩
def width (s : I) : ℝ := √(1-(s.1-1/2)^2)
lemma width_sq (s : I) : width s^2 = 1-(s.1-1/2)^2 :=
  Real.sq_sqrt (by nlinarith [s.2.1,s.2.2])
lemma width_pos (s : I) : 0 < width s := Real.sqrt_pos.mpr (by nlinarith [s.2.1,s.2.2])
lemma width_symm (s : I) : width (σ s) = width s := by
  unfold width
  rw [coe_symm_eq]
  congr 1; ring
lemma belt_on (z : Circle) (s : I) : Complex.normSq ((width s:ℂ)*z) + (s.1-1/2)^2 = 1 := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal,Circle.normSq_coe,mul_one,← pow_two,width_sq]; ring
/-- The belt of the sphere around the equator, seen in the projective plane. -/
def belt (F : Chapter07.Sky → Skin 4) (p : I × I) : Skin 4 :=
  F (place ((width p.2:ℂ)*Circle.exp (π*p.1.1)) (p.2.1-1/2) (belt_on _ _))
lemma cap_on (y : Solid 2) : Complex.normSq (((√3/2:ℝ):ℂ)*flat.symm y.1) + √(1-3/4*‖y.1‖^2)^2 = 1 := by
  have b := bound y
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg y.1]),Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq,flat.symm.norm_map]
  have : √3*√3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (‖y.1‖^2/4)*this
/-- The cap of the sphere above the belt. -/
def lid (F : Chapter07.Sky → Skin 4) (y : Solid 2) : Skin 4 := F (place _ _ (cap_on y))
lemma lid_high (y : Solid 2) : 1/2 ≤ √(1-3/4*‖y.1‖^2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg y.1,bound y])

include hc hf
lemma belt_strip : Strip (belt F) := by
  refine ⟨hc.comp (Continuous.subtype_mk (by unfold width; fun_prop) _),fun s => (hf _ _).mpr (Or.inr ?_),
    fun p q e => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change (width s:ℂ)*Circle.exp (π*(1:ℝ)) = -((width (σ s):ℂ)*Circle.exp (π*(0:ℝ)))
      rw [width_symm,← mul_neg,← Circle.coe_neg,turn_neg,zero_add]
    · change s.1-1/2 = -((1-s.1)-1/2); ring
  · have scale {s : I} {z w : Circle} (k : (width s:ℂ)*z = (width s:ℂ)*w) : z = w :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (width_pos s).ne') k)
    rcases (hf _ _).mp e with k | k
    · have a : p.2.1-1/2 = q.2.1-1/2 := congrArg (fun x : Chapter07.Sky => x.val.2) k
      have a' : p.2 = q.2 := Subtype.ext (by linarith)
      have c : (width p.2:ℂ)*Circle.exp (π*p.1.1) = (width q.2:ℂ)*Circle.exp (π*q.1.1) :=
        congrArg (fun x : Chapter07.Sky => x.val.1) k
      rw [a'] at c
      exact Or.inl (Prod.ext (turn_inj (scale c)) a')
    · have a : p.2.1-1/2 = -(q.2.1-1/2) := congrArg (fun x : Chapter07.Sky => x.val.2) k
      have a' : q.2 = σ p.2 := Subtype.ext (by rw [coe_symm_eq]; linarith)
      have c : (width p.2:ℂ)*Circle.exp (π*p.1.1) = -((width q.2:ℂ)*Circle.exp (π*q.1.1)) :=
        congrArg (fun x : Chapter07.Sky => x.val.1) k
      rw [a',width_symm,← mul_neg,← Circle.coe_neg] at c
      exact Or.inr ⟨turn_opposite (scale c),a'⟩

theorem no_plane : False := by
  have hb : Strip (belt F) := belt_strip hc hf
  have dc : Continuous (lid F) := hc.comp (Continuous.subtype_mk
    (by have := flat.symm.continuous; fun_prop) _)
  have root : (√3/2:ℝ) ≠ 0 := by positivity
  have di : Function.Injective (lid F) := fun x y e => by
    rcases (hf _ _).mp e with k | k
    · have c : ((√3/2:ℝ):ℂ)*flat.symm x.1 = ((√3/2:ℝ):ℂ)*flat.symm y.1 :=
        congrArg (fun x : Chapter07.Sky => x.val.1) k
      exact Subtype.ext (flat.symm.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr root) c))
    · have a : √(1-3/4*‖x.1‖^2) = -√(1-3/4*‖y.1‖^2) := congrArg (fun x : Chapter07.Sky => x.val.2) k
      linarith [lid_high x,lid_high y]
  have half : √(1-3/4*1^2) = (1/2:ℝ) := by
    rw [show (1-3/4*1^2:ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have w1 : width 1 = √3/2 := by
    unfold width
    rw [show (1-((1:I).1-1/2)^2:ℝ) = 3/2^2 by change (1-((1:ℝ)-1/2)^2:ℝ) = _; norm_num,
      Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num)]
  let disc (z : Circle) : Solid 2 := ⟨flat z,mem_closedBall_zero_iff.mpr
    ((flat.norm_map _).trans (Circle.norm_coe z)).le⟩
  have size (z : Circle) : ‖(disc z).1‖ = 1 := (flat.norm_map _).trans (Circle.norm_coe z)
  have high (t : I) : belt F (t,1) = lid F (disc (Circle.exp (π*t.1))) := by
    refine congrArg F (Subtype.ext (Prod.ext ?_ ?_))
    · change (width 1:ℂ)*_ = ((√3/2:ℝ):ℂ)*flat.symm (flat _)
      rw [flat.symm_apply_apply,w1]
    · change (1:ℝ)-1/2 = √(1-3/4*‖(disc _).1‖^2)
      rw [size,half]; norm_num
  have low (t : I) : belt F (t,0) = lid F (disc (-Circle.exp (π*t.1))) := by
    refine (hf _ _).mpr (Or.inr (Subtype.ext (Prod.ext ?_ ?_)))
    · change (width 0:ℂ)*_ = -(((√3/2:ℝ):ℂ)*flat.symm (flat _))
      rw [flat.symm_apply_apply,show width 0 = width 1 by rw [← width_symm,symm_zero],w1,Circle.coe_neg,
        mul_neg,neg_neg]
    · change (0:ℝ)-1/2 = -√(1-3/4*‖(disc _).1‖^2)
      rw [size,half]; norm_num
  have gr : range (fun z => lid F (disc z)) = belt F '' {p | p.2 = 1 ∨ p.2 = 0} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl | rfl⟩ := half_turn z
      · exact ⟨(t,1),Or.inl rfl,high t⟩
      · exact ⟨(t,0),Or.inr rfl,low t⟩
    · rintro ⟨⟨t,s⟩,k | k,rfl⟩
      · obtain rfl : s = 1 := k
        exact ⟨_,(high t).symm⟩
      · obtain rfl : s = 0 := k
        exact ⟨_,(low t).symm⟩
  have meet : range (belt F) ∩ range (lid F) = belt F '' {p | p.2 = 1 ∨ p.2 = 0} := by
    refine Subset.antisymm ?_ (subset_inter (image_subset_range _ _) ?_)
    · rintro _ ⟨⟨p,rfl⟩,y,e⟩
      refine ⟨p,?_,rfl⟩
      have l := lid_high y
      rcases (hf _ _).mp e with k | k
      · have a : √(1-3/4*‖y.1‖^2) = p.2.1-1/2 := congrArg (fun x : Chapter07.Sky => x.val.2) k
        exact Or.inl (Subtype.ext (le_antisymm p.2.2.2 (by change (1:ℝ) ≤ p.2.1; linarith)))
      · have a : √(1-3/4*‖y.1‖^2) = -(p.2.1-1/2) := congrArg (fun x : Chapter07.Sky => x.val.2) k
        exact Or.inr (Subtype.ext (le_antisymm (by change p.2.1 ≤ (0:ℝ); linarith) p.2.2.1))
    · rw [← gr]; rintro _ ⟨z,rfl⟩; exact mem_range_self _
  have gc : Continuous fun z => lid F (disc z) := dc.comp
    ((flat.continuous.comp continuous_subtype_val).subtype_mk _)
  have gi : Function.Injective fun z => lid F (disc z) := fun z w e =>
    Circle.ext (flat.injective (congrArg Subtype.val (di e)))
  have sub : belt F '' {p | p.2 = 1 ∨ p.2 = 0} ⊆ range (lid F) := meet ▸ inter_subset_right
  have l := hb.loops fun p => acyclic_point p
  exact band_blocked (isCompact_range hb.cont).isClosed (isCompact_range dc).isClosed meet l.1
    (fun z hz => ⟨0,Submodule.zero_mem _,by
      rw [smul_zero,sub_zero]
      exact bounds_mono (compl_subset_compl.mpr sub)
        (acyclic_solid (fun p => acyclic_point p) dc di 1 hz)⟩) l.2 (gr ▸ circle_class gc gi)
end Plane

lemma into_sphere : ∃ f : Point 3 → Skin 4, Continuous f ∧ Function.Injective f := by
  obtain ⟨v,hv⟩ := NormedSpace.sphere_nonempty (x := (0 : Point 4)) (r := 1) |>.mpr zero_le_one
  exact ⟨wrap ⟨v,hv⟩,(wrap_open _).continuous,(wrap_open _).injective⟩

end
end Kinsey.TopologyOfSurfaces.Chapter10.Removal

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter02 Chapter10.Removal

/-- Page 67. No continuous map of the Klein bottle into three-space is one-to-one. -/
theorem p073_l08 : ¬ ∃ f : KleinBottle → Point 3, Continuous f ∧ Function.Injective f := by
  rintro ⟨f,hc,hi⟩
  obtain ⟨g,gc,gi⟩ := into_sphere
  obtain ⟨e⟩ := Chapter07.exercise_7_10_model
  have c := Chapter07.exercise_7_10_cover
  exact no_bottle (F := g ∘ f ∘ e.symm ∘ Chapter07.bottleCover)
    (gc.comp (hc.comp (e.symm.continuous.comp c.1.1.continuous)))
    fun x y => (gi.comp (hi.comp e.symm.injective)).eq_iff.trans (c.2 x y)
abbrev KleinBottleNotInSpace := p073_l08

/-- Page 71. No continuous map of the projective plane into three-space is one-to-one. -/
theorem p077_l07 : ¬ ∃ f : ProjectivePlane → Point 3, Continuous f ∧ Function.Injective f := by
  rintro ⟨f,hc,hi⟩
  obtain ⟨g,gc,gi⟩ := into_sphere
  have c := Chapter07.figure_7_20
  exact no_plane (F := g ∘ f ∘ Chapter07.lines) (gc.comp (hc.comp c.1))
    fun x y => (gi.comp hi).eq_iff.trans (c.2.2 x y)
abbrev ProjectivePlaneNotInSpace := p077_l07

end Kinsey.TopologyOfSurfaces.Chapter04
