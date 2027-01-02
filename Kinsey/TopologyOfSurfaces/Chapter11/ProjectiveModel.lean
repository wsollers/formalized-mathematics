import Kinsey.TopologyOfSurfaces.Chapter11.LiftedFields
import Kinsey.TopologyOfSurfaces.Chapter07.Involutions

/-! The projective plane as a smooth surface: a point of the sphere goes to the
table of products of its coordinates, which opposite points share. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Metric Set Filter Topology
open scoped ContDiff InnerProductSpace
noncomputable section

variable {n N : ℕ} {M : Set (Point N)}

/-- A chart cut down to a round disc about the origin. -/
def Window.shrink (W : Window n M) {r : ℝ} (hr : 0 < r) : Window n M :=
  let b := OpenPartialHomeomorph.univBall (E := Point n) 0 r
  have src : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  { map := fun y => W.map (b y)
    opened := W.opened.comp (b.to_isOpenEmbedding src)
    smooth := W.smooth.comp OpenPartialHomeomorph.contDiff_univBall
    back := fun y => by
      obtain ⟨G,hG,eG⟩ := W.back (b y)
      have left (z : Point n) : b.symm (b z) = z := b.left_inv (src ▸ mem_univ z)
      have inb : b y ∈ ball (0 : Point n) r := by
        rw [← OpenPartialHomeomorph.univBall_target (0 : Point n) hr]
        exact b.map_source (src ▸ mem_univ y)
      have sm : ContDiffAt ℝ ∞ b.symm (G (W.map (b y)).val) := by
        rw [eG.self_of_nhds]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds inb)
      refine ⟨b.symm ∘ G,ContDiffAt.comp _ sm hG,?_⟩
      have c : Continuous b := (b.to_isOpenEmbedding src).continuous
      filter_upwards [c.continuousAt.eventually eG] with z hz
      change b.symm (G (W.map (b z)).val) = z
      rw [hz,left] }

lemma Window.shrink_map (W : Window n M) {r : ℝ} (hr : 0 < r) (y : Point n) :
    ∃ z ∈ ball (0 : Point n) r, (W.shrink hr).map y = W.map z := by
  refine ⟨OpenPartialHomeomorph.univBall (0 : Point n) r y,?_,rfl⟩
  rw [← OpenPartialHomeomorph.univBall_target (0 : Point n) hr]
  exact (OpenPartialHomeomorph.univBall (0 : Point n) r).map_source
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

/-- The table of products of the coordinates. -/
private def grid (x : Point 3) : Point (3*3) :=
  WithLp.toLp 2 fun k => x (finProdFinEquiv.symm k).1 * x (finProdFinEquiv.symm k).2

private def along (p : Point 3) (a : Point (3*3)) : Point 3 :=
  WithLp.toLp 2 fun i => ∑ j, a (finProdFinEquiv (i,j)) * p j

private lemma along_grid (p x : Point 3) : along p (grid x) = ⟪p,x⟫_ℝ • x := by
  ext i
  change ∑ j, x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 *
    x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 * p j = ⟪p,x⟫_ℝ * x i
  simp only [Equiv.symm_apply_apply]
  rw [PiLp.inner_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = x j * p j * x i
  ring

private lemma grid_smooth : ContDiff ℝ ∞ grid := contDiff_euclidean.mpr fun k =>
  (contDiff_euclidean.mp contDiff_id (finProdFinEquiv.symm k).1).mul
    (contDiff_euclidean.mp contDiff_id (finProdFinEquiv.symm k).2)

private lemma along_smooth (p : Point 3) : ContDiff ℝ ∞ (along p) := contDiff_euclidean.mpr fun i => by
  change ContDiff ℝ ∞ fun a : Point (3*3) => ∑ j, a (finProdFinEquiv (i,j)) * p j
  exact ContDiff.sum fun j _ => (contDiff_euclidean.mp contDiff_id (finProdFinEquiv (i,j))).mul
    contDiff_const

/-- The image of the sphere. -/
private def Table : Set (Point (3*3)) := range fun x : UnitTwoSphere => grid x.val

private def fold (x : UnitTwoSphere) : Table := ⟨grid x.val,x,rfl⟩

private lemma self (x : UnitTwoSphere) : ⟪x.val,x.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x]; norm_num

private lemma fold_two (x y : UnitTwoSphere) : fold x = fold y ↔ y = x ∨ y = -x := by
  constructor
  · intro e
    have g : grid x.val = grid y.val := congrArg Subtype.val e
    have k : x.val = ⟪x.val,y.val⟫_ℝ • y.val := by
      rw [← along_grid,← g,along_grid,self,one_smul]
    have a : |⟪x.val,y.val⟫_ℝ| = 1 := by
      have := congrArg norm k
      rw [norm_smul,norm_eq_of_mem_sphere x,norm_eq_of_mem_sphere y,mul_one] at this
      exact this.symm
    rcases eq_or_eq_neg_of_abs_eq a with c | c
    · rw [c,one_smul] at k
      exact .inl (Subtype.ext k.symm)
    · rw [c,neg_one_smul] at k
      exact .inr (Subtype.ext (show y.val = -x.val by rw [k,neg_neg]))
  · rintro (rfl | rfl)
    · rfl
    · refine Subtype.ext ?_
      ext k
      exact (neg_mul_neg _ _).symm

private lemma fold_cont : Continuous fold :=
  (grid_smooth.continuous.comp continuous_subtype_val).subtype_mk _

private lemma fold_onto : Function.Surjective fold := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

private lemma fold_open : IsOpenMap fold := fun U hU => by
  have q : IsQuotientMap fold := IsQuotientMap.of_surjective_continuous fold_onto fold_cont
  rw [← q.isOpen_preimage]
  have : fold ⁻¹' (fold '' U) = U ∪ Neg.neg ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      rcases (fold_two x y).mp e.symm with rfl | rfl
      · exact .inl hy
      · exact .inr hy
    · rintro (hx | hx)
      · exact ⟨x,hx,rfl⟩
      · exact ⟨-x,hx,((fold_two x (-x)).mpr (.inr rfl)).symm⟩
  rw [this]
  exact hU.union (hU.preimage continuous_neg)

/-- The open hemisphere about a point, as a chart. -/
private def half (p : UnitTwoSphere) : Window 2 (sphere (0 : Point 3) 1) :=
  (stereo (-p)).shrink (r := 2) (by norm_num)

private lemma half_up (p : UnitTwoSphere) (y : Point 2) : 0 < ⟪p.val,((half p).map y).val⟫_ℝ := by
  obtain ⟨z,hz,e⟩ := (stereo (-p)).shrink_map (r := 2) (by norm_num) y
  have k := stereo_height (-p) z
  change ⟪-p.val,_⟫_ℝ = _ at k
  rw [inner_neg_left] at k
  change 0 < ⟪p.val,(((stereo (-p)).shrink _).map y).val⟫_ℝ
  rw [e]
  have s : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
  have neg : (‖z‖^2-4)/(‖z‖^2+4) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) (by positivity)
  linarith

private def halfFold (p : UnitTwoSphere) : Window 2 Table where
  map y := fold ((half p).map y)
  opened := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (fold_cont.comp (half p).opened.continuous) (fun y z e => ?_)
      (fold_open.comp (half p).opened.isOpenMap)
    rcases (fold_two _ _).mp e with k | k
    · exact ((half p).opened.injective k).symm
    · have a := half_up p y
      have b := half_up p z
      rw [k] at b
      change 0 < ⟪p.val,-((half p).map y).val⟫_ℝ at b
      rw [inner_neg_right] at b
      linarith
  smooth := grid_smooth.comp (half p).smooth
  back y := by
    obtain ⟨G,hG,eG⟩ := (half p).back y
    have norm (z : Point 2) : ‖along p.val (grid ((half p).map z).val)‖⁻¹ •
        along p.val (grid ((half p).map z).val) = ((half p).map z).val := by
      rw [along_grid,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg (half_up p z).le,
        smul_smul,inv_mul_cancel₀ (half_up p z).ne',one_smul]
    have ne : along p.val (grid ((half p).map y).val) ≠ 0 := by
      rw [along_grid]
      exact smul_ne_zero (half_up p y).ne' (ne_zero_of_mem_unit_sphere _)
    have A : ContDiffAt ℝ ∞ (along p.val) (grid ((half p).map y).val) :=
      (along_smooth p.val).contDiffAt
    refine ⟨fun a => G (‖along p.val a‖⁻¹ • along p.val a),?_,?_⟩
    · refine ContDiffAt.comp (g := G) _ ?_ (((A.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul A)
      change ContDiffAt ℝ ∞ G (‖along p.val (grid ((half p).map y).val)‖⁻¹ •
        along p.val (grid ((half p).map y).val))
      rw [norm]
      exact hG
    · filter_upwards [eG] with z hz
      change G (‖along p.val (grid ((half p).map z).val)‖⁻¹ •
        along p.val (grid ((half p).map z).val)) = z
      rw [norm,hz]

private lemma half_mem (p : UnitTwoSphere) : p ∈ range (half p).map := by
  refine ⟨0,?_⟩
  change (stereo (-p)).map (OpenPartialHomeomorph.univBall 0 2 0) = p
  rw [OpenPartialHomeomorph.univBall_apply_zero,stereo_zero,neg_neg]

/-- A space with such a map from the sphere is the projective plane of Example 7.17. -/
theorem antipodal_plane {M : Set (Point N)} {q : UnitTwoSphere → M} (hq : Continuous q)
    (onto : Function.Surjective q) (two : ∀ x y, q x = q y ↔ y = x ∨ y = -x) :
    Nonempty (M ≃ₜ Chapter04.ProjectivePlane) := by
  let g := Chapter04.globeCoordinates
  have : CompactSpace Chapter01.Globe := g.symm.compactSpace
  have hf : IsQuotientMap (q ∘ g) := IsQuotientMap.of_surjective_continuous
    (onto.comp g.surjective) (hq.comp g.continuous)
  have hl : IsQuotientMap Chapter07.lines := IsQuotientMap.of_surjective_continuous
    Chapter07.figure_7_20.2.1 Chapter07.figure_7_20.1
  have neg (x : Chapter01.Globe) : g (Chapter01.opposite x) = -g x := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> rfl
  refine Chapter04.p078_l02 hf hl fun x y => ?_
  rw [Chapter07.figure_7_20.2.2]
  refine (two _ _).trans (or_congr ?_ ?_)
  · exact g.injective.eq_iff.trans eq_comm
  · constructor
    · intro e
      exact g.injective (((neg y).trans ((congrArg Neg.neg e).trans (neg_neg _))).symm)
    · rintro rfl
      exact ((congrArg Neg.neg (neg y)).trans (neg_neg _)).symm

/-- There is a smooth projective plane in space of nine dimensions, with a local
diffeomorphism from the sphere onto it that identifies exactly the opposite
points. So `p243_l15` is not about nothing. -/
theorem projective_smooth : ∃ M : Set (Point 9), SmoothSubmanifold 2 M ∧
    ∃ q : UnitTwoSphere → M, LocalDiffeomorphism 2 q ∧ Function.Surjective q ∧
      ∀ x y, q x = q y ↔ y = x ∨ y = -x := by
  refine ⟨Table,smooth_of_windows fun t => ?_,fold,fun x => ?_,fold_onto,fold_two⟩
  · obtain ⟨x,rfl⟩ := fold_onto t
    obtain ⟨y,hy⟩ := half_mem x
    exact ⟨halfFold x,y,congrArg fold hy⟩
  · exact ⟨half x,halfFold x,half_mem x,fun _ => rfl⟩

end
end Kinsey.TopologyOfSurfaces.Chapter11
