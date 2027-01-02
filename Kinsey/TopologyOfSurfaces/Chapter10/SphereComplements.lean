import Kinsey.TopologyOfSurfaces.Chapter10.PointClasses
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Removing an embedded sphere from a sphere leaves one free class of reduced homology. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10.Removal
open Set unitInterval Topology Metric Module Chapter09.Small Chapter02
noncomputable section
variable {R : Type*} [CommRing R] {k n : ℕ}

instance point_rank (n : ℕ) : Fact (finrank ℝ (Point (n+1)) = n+1) := ⟨by simp [Point]⟩

/-- The sphere as the plane with a point added. -/
def wrap (v : Skin (n+1)) : Point n → Skin (n+1) := (stereographic' n v).symm
lemma wrap_open (v : Skin (n+1)) : IsOpenEmbedding (wrap v) :=
  (stereographic' n v).symm.to_isOpenEmbedding (stereographic'_target v)
lemma wrap_range (v : Skin (n+1)) : range (wrap v) = {v}ᶜ := by
  have e := (stereographic' n v).symm.image_source_eq_target
  rw [OpenPartialHomeomorph.symm_source,stereographic'_target,image_univ,
    OpenPartialHomeomorph.symm_target,stereographic'_source] at e
  exact e

instance skin_locally (n : ℕ) : LocallyPathConnectedSpace (Skin (n+1)) :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _

theorem acyclic_point (v : Skin (n+1)) : Acyclic R ({v}ᶜ : Set (Skin (n+1))) := fun m => by
  let g : C(Point n,Skin (n+1)) := ⟨wrap v,(wrap_open v).continuous⟩
  have k := (clear_image (R := R) (n := m) (g := g) (wrap_open v).isEmbedding univ).mpr (clear_contractible m)
  change Clear R (wrap v '' univ) m at k
  rwa [image_univ,wrap_range] at k

lemma cons_norm (a : ℝ) (y : Point k) :
    ‖(WithLp.toLp 2 (Fin.cons a y.ofLp : Fin (k+1) → ℝ) : Point (k+1))‖^2 = a^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp
lemma cons_cont {Y : Type*} [TopologicalSpace Y] {a : Y → ℝ} {y : Y → Point k} (ha : Continuous a)
    (hy : Continuous y) :
    Continuous fun t => (WithLp.toLp 2 (Fin.cons (a t) (y t).ofLp : Fin (k+1) → ℝ) : Point (k+1)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Fin.cases ha
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hy) i)
lemma skin_mk {x : Point k} (h : ‖x‖^2 = 1) : x ∈ sphere (0 : Point k) 1 := by
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg x]

/-- The equator of a sphere. -/
def equator (k : ℕ) (y : Skin k) : Skin (k+1) :=
  ⟨WithLp.toLp 2 (Fin.cons 0 y.1.ofLp),skin_mk (by rw [cons_norm,unit y]; norm_num)⟩
/-- A closed half of a sphere, over the ball. -/
def dome (k : ℕ) (s : ℝ) (hs : s^2 = 1) (y : Solid k) : Skin (k+1) :=
  ⟨WithLp.toLp 2 (Fin.cons (s * √(1-‖y.1‖^2)) y.1.ofLp),skin_mk (by
    have b := bound y
    rw [cons_norm,mul_pow,hs,Real.sq_sqrt (by nlinarith [norm_nonneg y.1])]; ring)⟩
lemma equator_cont : Continuous (equator k) := (cons_cont continuous_const continuous_subtype_val).subtype_mk _
lemma dome_cont {s : ℝ} (hs : s^2 = 1) : Continuous (dome k s hs) :=
  (cons_cont (continuous_const.mul (by fun_prop)) continuous_subtype_val).subtype_mk _
lemma equator_inj : Function.Injective (equator k) := fun x y h => Subtype.ext (by
  ext i; exact congrArg (fun z : Skin (k+1) => z.1 i.succ) h)
lemma dome_inj {s : ℝ} (hs : s^2 = 1) : Function.Injective (dome k s hs) := fun x y h => Subtype.ext (by
  ext i; exact congrArg (fun z : Skin (k+1) => z.1 i.succ) h)

lemma skin_split (x : Skin (k+1)) : (x.1 0)^2 + ‖(WithLp.toLp 2 (Fin.tail x.1.ofLp) : Point k)‖^2 = 1 := by
  rw [← cons_norm,Fin.cons_self_tail]
  change ‖x.1‖^2 = 1
  rw [unit x,one_pow]
lemma dome_range {s : ℝ} (hs : s^2 = 1) : range (dome k s hs) = {x | 0 ≤ s * x.1 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change 0 ≤ s * (s * √(1-‖y.1‖^2))
    rw [← mul_assoc,← _root_.sq,hs,one_mul]
    exact Real.sqrt_nonneg _
  · intro h
    have e := skin_split x
    let y : Point k := WithLp.toLp 2 (Fin.tail x.1.ofLp)
    change (x.1 0)^2 + ‖y‖^2 = 1 at e
    refine ⟨⟨y,mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg y,_root_.sq_nonneg (x.1 0)])⟩,
      Subtype.ext ?_⟩
    change WithLp.toLp 2 (Fin.cons (s * √(1-‖y‖^2)) y.ofLp) = x.1
    have r : √(1-‖y‖^2) = s * x.1 0 := by
      rw [show 1-‖y‖^2 = (s * x.1 0)^2 by rw [mul_pow,hs]; linarith,Real.sqrt_sq h]
    rw [r,← mul_assoc,← _root_.sq,hs,one_mul]
    change WithLp.toLp 2 (Fin.cons (x.1.ofLp 0) (Fin.tail x.1.ofLp)) = x.1
    rw [Fin.cons_self_tail]
lemma equator_range : range (equator k) = {x | x.1 0 = 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩; rfl
  · intro h
    have e := skin_split x
    rw [show x.1 0 = 0 from h] at e
    refine ⟨⟨WithLp.toLp 2 (Fin.tail x.1.ofLp),skin_mk (by linarith)⟩,Subtype.ext ?_⟩
    change WithLp.toLp 2 (Fin.cons 0 (Fin.tail x.1.ofLp)) = x.1
    rw [← show x.1.ofLp 0 = 0 from h,Fin.cons_self_tail]

lemma plus : (1:ℝ)^2 = 1 := by norm_num
lemma minus : (-1:ℝ)^2 = 1 := by norm_num

section
variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : Skin (k+1) → X} {m : ℕ}

lemma dome_open (hf : Continuous f) {s : ℝ} (hs : s^2 = 1) : IsOpen (range (f ∘ dome k s hs))ᶜ :=
  (isCompact_range (hf.comp (dome_cont hs))).isClosed.isOpen_compl
omit [TopologicalSpace X] [T2Space X] in
lemma domes_inter : (range (f ∘ dome k 1 plus))ᶜ ∩ (range (f ∘ dome k (-1) minus))ᶜ = (range f)ᶜ := by
  rw [← compl_union,range_comp,range_comp,← image_union,dome_range,dome_range]
  congr 1
  rw [← image_univ]
  congr 1
  exact eq_univ_of_forall fun x => (le_total 0 (x.1 0)).imp (fun h => by
    change 0 ≤ 1 * x.1 0; linarith) fun h => by change 0 ≤ -1 * x.1 0; linarith
omit [TopologicalSpace X] [T2Space X] in
lemma domes_union (hi : Function.Injective f) :
    (range (f ∘ dome k 1 plus))ᶜ ∪ (range (f ∘ dome k (-1) minus))ᶜ = (range (f ∘ equator k))ᶜ := by
  rw [← compl_inter,range_comp,range_comp,← image_inter hi,dome_range,dome_range,range_comp,equator_range]
  congr 2
  ext x
  change (0 ≤ 1 * x.1 0 ∧ 0 ≤ -1 * x.1 0) ↔ x.1 0 = 0
  constructor
  · rintro ⟨a,b⟩; linarith
  · intro h; rw [h]; norm_num

/-- Removing a sphere against removing its equator. -/
theorem class_equator (point : ∀ p : X, Acyclic R ({p}ᶜ : Set X)) (hf : Continuous f)
    (hi : Function.Injective f) :
    OneClass R (range f)ᶜ m ↔ OneClass R (range (f ∘ equator k))ᶜ (m+1) := by
  have a {s : ℝ} (hs : s^2 = 1) : Acyclic R (range (f ∘ dome k s hs))ᶜ :=
    acyclic_solid point (hf.comp (dome_cont hs)) (hi.comp (dome_inj hs))
  rw [← domes_inter,← domes_union hi]
  exact ⟨class_up (dome_open hf plus) (dome_open hf minus) (a plus _) (a minus _) (a plus _) (a minus _),
    class_down (dome_open hf plus) (dome_open hf minus) (a plus _) (a minus _) (a plus _) (a minus _)⟩
end

lemma equator_class [Nontrivial R] (n : ℕ) : OneClass R (range (equator n))ᶜ 0 := by
  have e : (range (equator n))ᶜ = (range (dome n (-1) minus))ᶜ ∪ (range (dome n 1 plus))ᶜ := by
    have k := domes_union (f := (id : Skin (n+1) → Skin (n+1))) Function.injective_id
    rw [Function.id_comp,Function.id_comp,Function.id_comp] at k
    rw [← k,union_comm]
  rw [e]
  have a {s : ℝ} (hs : s^2 = 1) : Acyclic R (range (dome n s hs))ᶜ :=
    acyclic_solid acyclic_point (dome_cont hs) (dome_inj hs)
  have o {s : ℝ} (hs : s^2 = 1) : IsOpen (range (dome n s hs))ᶜ :=
    (isCompact_range (dome_cont hs)).isClosed.isOpen_compl
  let pole (s : ℝ) (hs : s^2 = 1) : Skin (n+1) :=
    ⟨WithLp.toLp 2 (Fin.cons s (0 : Point n).ofLp),skin_mk (by rw [cons_norm,hs,norm_zero]; norm_num)⟩
  refine pieces_class (p := pole 1 plus) (q := pole (-1) minus) (o minus) (o plus) ?_ ?_ ?_ (a minus 0) (a plus 0)
  · rw [dome_range,dome_range,disjoint_left]
    intro x h h'
    change ¬ 0 ≤ -1 * x.1 0 at h
    change ¬ 0 ≤ 1 * x.1 0 at h'
    push Not at h h'
    linarith
  · rw [dome_range]; change ¬ (0:ℝ) ≤ -1 * 1; norm_num
  · rw [dome_range]; change ¬ (0:ℝ) ≤ 1 * -1; norm_num

/-- The sphere itself has one free class, in its own dimension. -/
theorem sphere_class [Nontrivial R] (n : ℕ) : OneClass R (univ : Set (Skin (n+1))) n := by
  have go (m k : ℕ) (e : k + m = n) : ∃ f : Skin k → Skin (n+1), Continuous f ∧ Function.Injective f ∧
      OneClass R (range f)ᶜ m := by
    induction m generalizing k with
    | zero => subst e; exact ⟨equator k,equator_cont,equator_inj,equator_class k⟩
    | succ m ih =>
      obtain ⟨f,hc,hi,hf⟩ := ih (k+1) (by omega)
      exact ⟨f ∘ equator k,hc.comp equator_cont,hi.comp equator_inj,(class_equator acyclic_point hc hi).mp hf⟩
  obtain ⟨f,_,_,hf⟩ := go n 0 (zero_add n)
  have none : IsEmpty (Skin 0) := ⟨fun x => by
    have h := unit x
    rw [Subsingleton.elim x.1 0,norm_zero] at h
    exact zero_ne_one h⟩
  rwa [range_eq_empty,compl_empty] at hf

/-- The complement of an embedded sphere of dimension k - 1 in the sphere of dimension k + m. -/
theorem removed_sphere [Nontrivial R] (m k : ℕ) {f : Skin k → Skin (k+m+1)} (hc : Continuous f)
    (hi : Function.Injective f) : OneClass R (range f)ᶜ m := by
  have go (n k m : ℕ) (e : k + m = n) (f : Skin k → Skin (n+1)) (hc : Continuous f)
      (hi : Function.Injective f) : OneClass R (range f)ᶜ m := by
    induction k generalizing m with
    | zero =>
      have none : IsEmpty (Skin 0) := ⟨fun x => by
        have h := unit x
        rw [Subsingleton.elim x.1 0,norm_zero] at h
        exact zero_ne_one h⟩
      rw [range_eq_empty,compl_empty,show m = n by omega]
      exact sphere_class n
    | succ k ih =>
      exact (class_equator acyclic_point hc hi).mpr
        (ih (m+1) (by omega) _ (hc.comp equator_cont) (hi.comp equator_inj))
  exact go _ k m rfl f hc hi

end
end Kinsey.TopologyOfSurfaces.Chapter10.Removal
