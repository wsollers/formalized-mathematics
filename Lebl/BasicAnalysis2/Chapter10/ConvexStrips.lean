import Lebl.BasicAnalysis2.Chapter10.Regions
import Mathlib.Analysis.Convex.Continuous

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Metric Filter
open scoped Matrix Topology Classical

variable {K : Set Plane} {a b : ℝ}

lemma chordContinuity {f : ℝ → ℝ} (h : ConvexOn ℝ (Icc a b) f) (p : a < b)
    (l : ∀ r, IsClosed {x ∈ Icc a b | f x ≤ r}) : ContinuousOn f (Icc a b) := by
  let L := fun t => (b-t)/(b-a)*f a + (t-a)/(b-a)*f b
  have u (x) (hx : x ∈ Icc a b) : f x ≤ L x := by
    have d := sub_pos.mpr p
    have m := h.2 (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le)
      (div_nonneg (sub_nonneg.mpr hx.2) d.le) (div_nonneg (sub_nonneg.mpr hx.1) d.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at m
    rwa [show (b-x)/(b-a)*a+(x-a)/(b-a)*b = x by field_simp; ring] at m
  intro x hx
  by_cases v : x ∈ Ioo a b
  · have e := h.continuousOn_interior
    rw [interior_Icc] at e
    exact (e.continuousAt (isOpen_Ioo.mem_nhds v)).continuousWithinAt
  have z : L x = f x := by
    have w : x = a ∨ x = b := by simp only [mem_Ioo] at v; grind [mem_Icc]
    rcases w with rfl|rfl <;> simp [L,(sub_pos.mpr p).ne']
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have w : x ∉ {t ∈ Icc a b | f t ≤ r} := fun q => hr.not_ge q.2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((l r).isOpen_compl.mem_nhds w)] with t ht k using lt_of_not_ge fun q => k ⟨ht,q⟩
  intro r hr
  have c : Continuous L := by unfold L; fun_prop
  filter_upwards [self_mem_nhdsWithin,c.continuousWithinAt.eventually
    (gt_mem_nhds (z.trans_lt hr))] with t ht k using (u t ht).trans_lt k

lemma lowFiber (c : IsCompact K) (v : Convex ℝ K) (p : a < b)
    (e : (fun z : Plane => z 0) '' K = Icc a b) (w : ℝ) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ ∀ x ∈ Icc a b,
      ∃ z ∈ K, z 0 = x ∧ w*z 1 = f x ∧ ∀ y ∈ K, y 0 = x → f x ≤ w*y 1 := by
  have best (x) (hx : x ∈ Icc a b) :
      ∃ z ∈ K, z 0 = x ∧ ∀ y ∈ K, y 0 = x → w*z 1 ≤ w*y 1 := by
    rw [← e] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have d : IsCompact (K ∩ {y | y 0 = z 0}) :=
      c.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
    obtain ⟨q,h,m⟩ := d.exists_isMinOn ⟨z,hz,rfl⟩
      (show ContinuousOn (fun y : Plane => w*y 1) _ by fun_prop)
    exact ⟨q,h.1,h.2,fun y hy h' => m ⟨hy,h'⟩⟩
  choose! z k d m using best
  let f := fun x => w*z x 1
  have h : ConvexOn ℝ (Icc a b) f := by
    refine ⟨convex_Icc a b,?_⟩
    intro x hx y hy r t hr ht s
    have u := m _ (convex_Icc a b hx hy hr ht s) _ (v (k x hx) (k y hy) hr ht s)
      (by simp [d x hx,d y hy])
    convert! u using 1
    all_goals try simp [f]
    all_goals ring
  refine ⟨f,chordContinuity h p (fun r => ?_),fun x hx => ⟨z x,k x hx,d x hx,rfl,m x hx⟩⟩
  have eq : {x ∈ Icc a b | f x ≤ r} =
      (fun y : Plane => y 0) '' (K ∩ {y | w*y 1 ≤ r}) := by
    ext x
    constructor
    · rintro ⟨h,t⟩; exact ⟨z x,⟨k x h,t⟩,d x h⟩
    rintro ⟨y,⟨hy,q⟩,rfl⟩
    have t : y 0 ∈ Icc a b := e ▸ mem_image_of_mem (fun y : Plane => y 0) hy
    exact ⟨t,(m _ t y hy rfl).trans q⟩
  rw [eq]
  exact ((c.inter_right (isClosed_le (by fun_prop) continuous_const)).image (continuous_apply 0)).isClosed

lemma convexStrip {s : Set Plane} (v : Convex ℝ s) (o : IsOpen s)
    (ne : s.Nonempty) (bd : Bornology.IsBounded s) : TypeI s := by
  have c := bd.isCompact_closure
  have q := v.closure
  have n := ne.mono (subset_closure : s ⊆ closure s)
  obtain ⟨l,hl,lm⟩ := c.exists_isMinOn n (continuous_apply 0).continuousOn
  obtain ⟨u,hu,um⟩ := c.exists_isMaxOn n (continuous_apply 0).continuousOn
  have inside (z) (hz : z ∈ s) : z 0 ∈ Ioo (l 0) (u 0) := by
    have e : Continuous (fun x : ℝ => (![x,z 1] : Plane)) := by
      apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
    have h : {x : ℝ | ![x,z 1] ∈ s} ∈ 𝓝 (z 0) :=
      (o.preimage e).mem_nhds (by change ![z 0,z 1] ∈ s; rwa [show ![z 0,z 1] = z by ext i; fin_cases i <;> rfl])
    rw [← interior_Icc,mem_interior_iff_mem_nhds]
    exact mem_of_superset h (fun _ k => ⟨lm (subset_closure k),um (subset_closure k)⟩)
  obtain ⟨x,hx⟩ := ne
  have p := (inside x hx).1.trans (inside x hx).2
  have proj : (fun z : Plane => z 0) '' closure s = Icc (l 0) (u 0) :=
    Subset.antisymm (image_subset_iff.mpr fun _ h => ⟨lm h,um h⟩)
      ((q.isPreconnected.image _ (continuous_apply 0).continuousOn).Icc_subset
        (mem_image_of_mem _ hl) (mem_image_of_mem _ hu))
  obtain ⟨f,hf,lo⟩ := lowFiber c q p proj 1
  obtain ⟨g,hg,hi⟩ := lowFiber c q p proj (-1)
  have eq : closure s = {z : Plane | z 0 ∈ Icc (l 0) (u 0) ∧ z 1 ∈ Icc (f (z 0)) (-g (z 0))} := by
    ext z
    by_cases a : z 0 ∈ Icc (l 0) (u 0)
    · obtain ⟨x,hx,ex,fx,m⟩ := lo _ a
      obtain ⟨y,hy,ey,gy,n⟩ := hi _ a
      constructor
      · intro h; exact ⟨a,by linarith [m z h rfl],by linarith [n z h rfl]⟩
      rintro ⟨_,b,d⟩
      have k : Convex ℝ {t : ℝ | (![z 0,t] : Plane) ∈ closure s} := by
        intro r hr t ht i j h k e
        have w := q hr ht h k e
        change ![z 0,i*r+j*t] ∈ closure s
        convert! w using 1
        ext a; fin_cases a <;> simp
        linear_combination -(z 0)*e
      have r : (![z 0,x 1] : Plane) ∈ closure s := by
        rwa [show (![z 0,x 1] : Plane) = x by ext i; fin_cases i; exact ex.symm; rfl]
      have t : (![z 0,y 1] : Plane) ∈ closure s := by
        rwa [show (![z 0,y 1] : Plane) = y by ext i; fin_cases i; exact ey.symm; rfl]
      have w : (![z 0,z 1] : Plane) ∈ closure s :=
        k.isPreconnected.Icc_subset r t ⟨by linarith,by linarith⟩
      rwa [show (![z 0,z 1] : Plane) = z by ext i; fin_cases i <;> rfl] at w
    exact iff_of_false (fun h => a ⟨lm h,um h⟩) (fun h => a h.1)
  refine ⟨l 0,u 0,f,fun x => -g x,p,hf,hg.neg,?_⟩
  ext z
  constructor
  · intro hz
    refine ⟨inside _ hz,?_⟩
    have e : Continuous (fun x : ℝ => (![z 0,x] : Plane)) := by
      apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
    rw [← interior_Icc,mem_interior_iff_mem_nhds]
    have h := (o.preimage e).mem_nhds (x := z 1)
      (by change ![z 0,z 1] ∈ s; rwa [show ![z 0,z 1] = z by ext i; fin_cases i <;> rfl])
    exact mem_of_superset h (fun _ k => (eq.subset (subset_closure k)).2)
  rintro ⟨h,r,t⟩
  have a := (hf.continuousAt (Icc_mem_nhds h.1 h.2)).comp (f := fun x : Plane => x 0) (continuous_apply 0).continuousAt
  have b := (hg.neg.continuousAt (Icc_mem_nhds h.1 h.2)).comp (f := fun x : Plane => x 0) (continuous_apply 0).continuousAt
  have m : interior (closure s) = s :=
    (v.interior_closure_eq_interior_of_nonempty_interior (by rw [o.interior_eq]; exact ⟨x,hx⟩)).trans o.interior_eq
  rw [← m,eq,mem_interior_iff_mem_nhds]
  filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h),
    a.eventually_lt ((continuous_apply (A := fun _ : Fin 2 => ℝ) 1).continuousAt (x := z)) r,
    (continuous_apply (A := fun _ : Fin 2 => ℝ) 1)|>.continuousAt (x := z) |>.eventually_lt b t] with y h r t
  exact ⟨Ioo_subset_Icc_self h,r.le,t.le⟩

theorem exercise_10_6_2 {s : Set Plane} (v : Convex ℝ s) (h : PiecewiseDomain s) :
    TypeIII s := by
  let T : Plane →ₗ[ℝ] Plane := {
    toFun := fun z => ![z 1,z 0]
    map_add' := by intros; ext i; fin_cases i <;> rfl
    map_smul' := by intros; ext i; fin_cases i <;> rfl }
  have invol (x) : T (T x) = x := by ext i; fin_cases i <;> rfl
  have c := T.continuous_of_finiteDimensional
  obtain ⟨b,k,o,_⟩ := h
  obtain ⟨x,hx⟩ := k.nonempty
  refine ⟨convexStrip v o ⟨x,hx⟩ b,convexStrip (v.linear_preimage T) (o.preimage c)
    ⟨T x,by change T (T x) ∈ s; rwa [invol]⟩ ?_⟩
  exact (b.isCompact_closure.image c).isBounded.subset fun x hx =>
    ⟨T x,subset_closure hx,invol x⟩
abbrev ConvexTypeIII := @exercise_10_6_2 -- 133:13-13 Minimize both signed ordinates on compact fibers; convexity and the endpoint chord give continuous graph bounds in both projections.

end Lebl.BasicAnalysis2.Chapter10
