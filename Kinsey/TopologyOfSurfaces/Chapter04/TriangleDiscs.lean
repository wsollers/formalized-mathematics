import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts
import Kinsey.TopologyOfSurfaces.Chapter04.CircleTurns
import Mathlib.Analysis.Convex.GaugeRescale

/-!
Every triangle of a triangulation is a closed disc, with a parametrization in which the
barycentric coordinates are the same functions for every triangle and every order of its
three vertices. Exchanging two vertices reverses the direction of travel along the boundary.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
noncomputable section

/-! ### The standard triangle -/

/-- A right triangle in the plane. -/
def wedge : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re+z.im ≤ 1}

lemma wedge_interior : interior wedge = {z | 0 < z.re ∧ 0 < z.im ∧ z.re+z.im < 1} := by
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM+Complex.imCLM
  have hL : Surjective L := fun x => ⟨x,by simp [L]⟩
  have e : wedge = Complex.re ⁻¹' Ici 0 ∩ (Complex.im ⁻¹' Ici 0 ∩ L ⁻¹' Iic 1) := rfl
  rw [e,interior_inter,interior_inter,Complex.interior_preimage_re,Complex.interior_preimage_im,
    L.interior_preimage hL,interior_Ici,interior_Iic]
  rfl

lemma wedge_closed : IsClosed wedge :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))

lemma wedge_convex : Convex ℝ wedge := by
  rintro z ⟨a,b,c⟩ w ⟨a',b',c'⟩ s t hs ht st
  refine ⟨?_,?_,?_⟩ <;> simp only [Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  · positivity
  · positivity
  · nlinarith

lemma wedge_bounded : Bornology.IsBounded wedge := by
  refine isBounded_closedBall (x := (0:ℂ)) (r := 2) |>.subset ?_
  rintro z ⟨a,b,c⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg a,abs_of_nonneg b]
  linarith

/-- Barycentric coordinates on the right triangle. -/
def wedgeCoordinates : wedge ≃ₜ stdSimplex ℝ (Fin 3) where
  toFun z := ⟨![1-z.val.re-z.val.im,z.val.re,z.val.im],by
    obtain ⟨z,a,b,c⟩ := z
    refine ⟨fun k => ?_,?_⟩
    · fin_cases k
      · change 0 ≤ 1-z.re-z.im; linarith
      · exact a
      · exact b
    · simp only [Fin.sum_univ_three,Matrix.cons_val]
      ring⟩
  invFun p := ⟨⟨p.val 1,p.val 2⟩,p.2.1 1,p.2.1 2,by
    have := p.2.2
    rw [Fin.sum_univ_three] at this
    have := p.2.1 0
    change p.val 1+p.val 2 ≤ 1
    linarith⟩
  left_inv z := rfl
  right_inv p := by
    have := p.2.2
    rw [Fin.sum_univ_three] at this
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k
    · change 1-p.val 1-p.val 2 = p.val 0; linarith
    · rfl
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    have r : Continuous fun z : wedge => z.val.re := Complex.continuous_re.comp continuous_subtype_val
    have i : Continuous fun z : wedge => z.val.im := Complex.continuous_im.comp continuous_subtype_val
    fin_cases k
    · exact (continuous_const.sub r).sub i
    · exact r
    · exact i
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have c (k : Fin 3) : Continuous fun p : stdSimplex ℝ (Fin 3) => p.val k :=
      (continuous_apply k).comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp ((c 1).prodMk (c 2))

theorem triangle_disc : ∃ σ : Chapter01.Disc ≃ₜ stdSimplex ℝ (Fin 3),
    ∀ z, ‖z.val‖ < 1 ↔ ∀ k, 0 < (σ z).val k := by
  obtain ⟨h,hi,hc,-⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    wedge_convex ⟨⟨1/4,1/4⟩,by rw [wedge_interior]; norm_num⟩ wedge_bounded
  rw [wedge_closed.closure_eq] at hc
  let f : wedge ≃ₜ Chapter01.Disc := (h.image wedge).trans (Homeomorph.setCongr hc)
  refine ⟨f.symm.trans wedgeCoordinates,fun z => ?_⟩
  obtain ⟨w,rfl⟩ := f.surjective z
  have e : (f w).val = h w.val := rfl
  rw [e,← mem_ball_zero_iff,← hi,h.injective.mem_set_image,wedge_interior]
  change _ ↔ ∀ k, 0 < (wedgeCoordinates (f.symm (f w))).val k
  rw [f.symm_apply_apply]
  constructor
  · rintro ⟨a,b,c⟩ k
    fin_cases k
    · change 0 < 1-w.val.re-w.val.im; linarith
    · exact a
    · exact b
  · intro k
    have c : 0 < 1-w.val.re-w.val.im := k 0
    exact ⟨k 1,k 2,by linarith⟩

/-- The closed disc as a triangle. -/
def triangular : Chapter01.Disc ≃ₜ stdSimplex ℝ (Fin 3) := triangle_disc.choose

lemma triangular_inner (z : Chapter01.Disc) : ‖z.val‖ < 1 ↔ ∀ k, 0 < (triangular z).val k :=
  triangle_disc.choose_spec z

/-! ### Exchanging two vertices -/

lemma turning_fixed {θ : Circle → Circle} (h : Turning θ) (twice : ∀ z, θ (θ z) = z) {u : Circle}
    (hu : θ u = u) (z : Circle) : θ z = z := by
  obtain ⟨f,-,mf,ef,pf⟩ := h
  have pp := Real.two_pi_pos
  obtain ⟨a,rfl⟩ := Circle.exp_surjective u
  rw [← ef] at hu
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp hu
  let g : ℝ → ℝ := fun x => f x-n*(2*Real.pi)
  have mg : StrictMono g := fun x y k => sub_lt_sub_right (mf k) _
  have ga : g a = a := by change f a-_ = a; rw [hn]; ring
  have gp : g (a+2*Real.pi) = a+2*Real.pi := by
    change f (a+2*Real.pi)-_ = _; rw [pf,hn]; ring
  have eg (x : ℝ) : Circle.exp (g x) = θ (Circle.exp x) := by
    rw [← ef]; exact Circle.exp_eq_exp.mpr ⟨-n,by change f x-_ = _; push_cast; ring⟩
  obtain ⟨x,⟨ax,xb⟩,rfl⟩ : ∃ x ∈ Ico a (a+2*Real.pi), Circle.exp x = z := by
    obtain ⟨y,rfl⟩ := Circle.exp_surjective z
    obtain ⟨m,hm,-⟩ := existsUnique_sub_zsmul_mem_Ico pp y a
    refine ⟨_,hm,Circle.exp_eq_exp.mpr ⟨-m,?_⟩⟩
    rw [zsmul_eq_mul]; push_cast; ring
  have gg : g (g x) = x := by
    have e : Circle.exp (g (g x)) = Circle.exp x := by rw [eg,eg,twice]
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp e
    have l : a ≤ g (g x) := by
      have := mg.monotone (mg.monotone ax); rwa [ga,ga] at this
    have r : g (g x) < a+2*Real.pi := by
      have := mg (mg xb); rwa [gp,gp] at this
    have k0 : k = 0 := by
      have l' : (-1:ℝ) < k := by nlinarith
      have r' : (k:ℝ) < 1 := by nlinarith
      have l'' : -1 < k := by exact_mod_cast l'
      have r'' : k < 1 := by exact_mod_cast r'
      omega
    rw [hk,k0]; simp
  have gx : g x = x := by
    rcases lt_trichotomy (g x) x with l | l | l
    · have := mg l; rw [gg] at this; exact absurd this l.not_gt
    · exact l
    · have := mg l; rw [gg] at this; exact absurd this l.not_gt
  rw [← eg,gx]

lemma weight_at (k : Fin 3) : Continuous fun p : stdSimplex ℝ (Fin 3) => p.val k :=
  (continuous_apply k).comp continuous_subtype_val

/-- The reflection of the standard triangle which exchanges the last two vertices. -/
def exchange : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3) where
  toFun p := ⟨fun k => p.val (Equiv.swap 1 2 k),fun k => p.2.1 _,
    (Equiv.sum_comp (Equiv.swap 1 2) p.val).trans p.2.2⟩
  invFun p := ⟨fun k => p.val (Equiv.swap 1 2 k),fun k => p.2.1 _,
    (Equiv.sum_comp (Equiv.swap 1 2) p.val).trans p.2.2⟩
  left_inv p := Subtype.ext (funext fun k => congrArg p.val (Equiv.swap_apply_self 1 2 k))
  right_inv p := Subtype.ext (funext fun k => congrArg p.val (Equiv.swap_apply_self 1 2 k))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    exact weight_at (Equiv.swap 1 2 k)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    exact weight_at (Equiv.swap 1 2 k)

lemma exchange_twice (p : stdSimplex ℝ (Fin 3)) : exchange (exchange p) = p :=
  exchange.symm_apply_apply p

/-- The corresponding reflection of the disc. -/
def turnDisc : Chapter01.Disc ≃ₜ Chapter01.Disc := (triangular.trans exchange).trans triangular.symm

lemma turnDisc_at (z : Chapter01.Disc) (k : Fin 3) :
    (triangular (turnDisc z)).val k = (triangular z).val (Equiv.swap 1 2 k) := by
  change (triangular (triangular.symm (exchange (triangular z)))).val k = _
  rw [triangular.apply_symm_apply]; rfl

lemma turnDisc_twice (z : Chapter01.Disc) : turnDisc (turnDisc z) = z := by
  change triangular.symm (exchange (triangular (triangular.symm (exchange (triangular z))))) = z
  rw [triangular.apply_symm_apply,exchange_twice,triangular.symm_apply_apply]

lemma turnDisc_inner (z : Chapter01.Disc) : ‖(turnDisc z).val‖ < 1 ↔ ‖z.val‖ < 1 := by
  rw [triangular_inner,triangular_inner]
  simp only [turnDisc_at]
  exact ⟨fun h k => by simpa using h (Equiv.swap 1 2 k),fun h k => h _⟩

lemma turnDisc_rim (u : Circle) : ∃ v, Chapter01.rim v = turnDisc (Chapter01.rim u) := by
  have h : ¬ ‖(Chapter01.rim u).val‖ < 1 := by
    change ¬ ‖(u:ℂ)‖ < 1
    rw [Circle.norm_coe]; exact lt_irrefl _
  exact rim_of (le_antisymm (mem_closedBall_zero_iff.mp (turnDisc _).2)
    (not_lt.mp fun k => h ((turnDisc_inner _).mp k)))

/-- Exchanging two vertices on the boundary of the triangle. -/
def turnRim (u : Circle) : Circle := (turnDisc_rim u).choose

lemma turnRim_spec (u : Circle) : Chapter01.rim (turnRim u) = turnDisc (Chapter01.rim u) :=
  (turnDisc_rim u).choose_spec

lemma turnRim_twice (u : Circle) : turnRim (turnRim u) = u :=
  rim_inj' (by rw [turnRim_spec,turnRim_spec,turnDisc_twice])

lemma turnRim_cont : Continuous turnRim := by
  refine IsInducing.subtypeVal.continuous_iff.mpr ?_
  exact (continuous_subtype_val.comp (turnDisc.continuous.comp Chapter01.rim_continuous)).congr
    fun u => congrArg (fun z : Chapter01.Disc => z.val) (turnRim_spec u).symm

lemma triangular_corner (k : Fin 3) : ∃ u, (triangular (Chapter01.rim u)).val = Pi.single k 1 := by
  obtain ⟨z,hz⟩ := triangular.surjective ⟨Pi.single k 1,single_mem_stdSimplex ℝ k⟩
  have hv : (triangular z).val = Pi.single k 1 := congrArg Subtype.val hz
  have h : ¬ ‖z.val‖ < 1 := by
    rw [triangular_inner,hv]
    intro h
    have := h (k+1)
    rw [Pi.single_eq_of_ne (by fin_cases k <;> decide)] at this
    exact lt_irrefl _ this
  obtain ⟨u,rfl⟩ := rim_of (le_antisymm (mem_closedBall_zero_iff.mp z.2) (not_lt.mp h))
  exact ⟨u,hv⟩

/-- Exchanging two vertices changes the direction of travel. -/
theorem turnRim_reverses : ¬ Turning turnRim := by
  intro h
  obtain ⟨u,hu⟩ := triangular_corner 0
  obtain ⟨v,hv⟩ := triangular_corner 1
  have e : turnRim u = u := by
    refine rim_inj' (triangular.injective (Subtype.ext (funext fun k => ?_)))
    rw [turnRim_spec,turnDisc_at,hu]
    fin_cases k <;> simp [Equiv.swap_apply_def]
  have := congrArg (fun w => (triangular (Chapter01.rim w)).val 1) (turning_fixed h turnRim_twice e v)
  change (triangular (Chapter01.rim (turnRim v))).val 1 = (triangular (Chapter01.rim v)).val 1 at this
  rw [turnRim_spec,turnDisc_at,hv] at this
  simp at this

/-! ### The triangles of a triangulation -/

section Tiles
variable {I V X : Type*} [DecidableEq V]

/-- The standard triangle laid on three labels in a given order. -/
def lay {s : Finset V} (α : Fin 3 ≃ s) (p : stdSimplex ℝ (Fin 3)) : Face s :=
  ⟨fun v => p.val (α.symm v),fun v => p.2.1 _,(Equiv.sum_comp α.symm p.val).trans p.2.2⟩

omit [DecidableEq V] in
lemma lay_cont {s : Finset V} (α : Fin 3 ≃ s) : Continuous (lay α) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  exact weight_at (α.symm v)

omit [DecidableEq V] in
lemma lay_inj {s : Finset V} (α : Fin 3 ≃ s) : Injective (lay α) := fun p q h =>
  Subtype.ext (funext fun k => by
    have := congrFun (congrArg Subtype.val h) (α k)
    change p.val (α.symm (α k)) = q.val (α.symm (α k)) at this
    rwa [α.symm_apply_apply] at this)

omit [DecidableEq V] in
lemma lay_onto {s : Finset V} (α : Fin 3 ≃ s) : Surjective (lay α) := fun p =>
  ⟨⟨fun k => p.val (α k),fun k => p.2.1 _,(Equiv.sum_comp α p.val).trans p.2.2⟩,
    Subtype.ext (funext fun v => congrArg p.val (α.apply_symm_apply v))⟩

variable [TopologicalSpace X] (T : Triangulation I V X) (i : I) (α : Fin 3 ≃ ↥(T.labels i))

def tileMap (z : Chapter01.Disc) : X := T.chart i (lay α (triangular z))

lemma tileMap_at (z : Chapter01.Disc) (k : Fin 3) :
    coordinate T (tileMap T i α z) (α k) = (triangular z).val k := by
  rw [tileMap,coordinate_chart,weight,dif_pos (α k).2]
  exact congrArg (triangular z).val (α.symm_apply_apply k)

lemma tileMap_range : range (tileMap T i α) = tile T i := by
  change range (T.chart i ∘ (lay α ∘ triangular)) = _
  exact ((lay_onto α).comp triangular.surjective).range_comp _

lemma tileMap_inj : Injective (tileMap T i α) := fun z w h =>
  triangular.injective (lay_inj α (weight_ext ((T.fibers _ _ _ _).mp h)))

lemma tileMap_core : tileMap T i α '' {z | ‖z.val‖ < 1} =
    {x | ∀ v ∈ T.labels i, 0 < coordinate T x v} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩ v hv
    have := tileMap_at T i α z (α.symm ⟨v,hv⟩)
    rw [α.apply_symm_apply] at this
    rw [this]
    exact (triangular_inner z).mp hz _
  · intro h
    obtain ⟨k,p,rfl⟩ := covered T x
    have sub : T.labels i ⊆ T.labels k := fun v hv => by
      by_contra n
      exact (h v hv).ne' (coordinate_off T ⟨p,rfl⟩ n)
    obtain rfl : i = k := T.unique (Finset.eq_of_subset_of_card_le sub (by rw [T.three,T.three]))
    obtain ⟨z,hz⟩ := (tileMap_range T i α).ge ⟨p,rfl⟩
    refine ⟨z,(triangular_inner z).mpr fun j => ?_,hz⟩
    rw [← tileMap_at T i α,hz]
    exact h _ (α j).2

lemma core_open (s : Finset V) : IsOpen {x | ∀ v ∈ s, 0 < coordinate T x v} := by
  have : {x | ∀ v ∈ s, 0 < coordinate T x v} = ⋂ v ∈ s, {x | 0 < coordinate T x v} := by
    ext x; simp
  rw [this]
  exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (coordinate_cont T v)

/-- A triangle as a closed disc. -/
def tilePatch [T2Space X] : Patch X where
  map := tileMap T i α
  embedding := (((T.continuous i).comp ((lay_cont α).comp triangular.continuous)).isClosedEmbedding
    (tileMap_inj T i α)).isEmbedding
  openCore := by rw [tileMap_core]; exact core_open T _

lemma tilePatch_turned [T2Space X] (z : Chapter01.Disc) :
    (tilePatch T i ((Equiv.swap 1 2).trans α)).map z = (tilePatch T i α).map (turnDisc z) := by
  change tileMap T i _ z = tileMap T i α _
  refine coordinate_inj T (funext fun v => ?_)
  by_cases hv : v ∈ T.labels i
  · obtain ⟨k,hk⟩ := α.surjective ⟨v,hv⟩
    have e : v = (α k).val := congrArg Subtype.val hk.symm
    rw [e,tileMap_at,turnDisc_at]
    have := tileMap_at T i ((Equiv.swap 1 2).trans α) z (Equiv.swap 1 2 k)
    rw [Equiv.trans_apply,Equiv.swap_apply_self] at this
    exact this
  · rw [coordinate_off T ((tileMap_range T i _).le (mem_range_self z)) hv,
      coordinate_off T ((tileMap_range T i α).le (mem_range_self _)) hv]

end Tiles
end
end Kinsey.TopologyOfSurfaces.Chapter04
