import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PuiseuxTheorem
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Segre
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 Chapter03 FiniteProjection SheetSelection
open scoped Topology

namespace DiscSelection
variable {n : ℕ} {Y M U : Set (Space n)} {p : Space n}

lemma select {Y : Set (Space n)} (a : EquationsAt 0 Y) (mem : 0 ∈ Y)
    (acc : ¬ ∀ᶠ z in 𝓝 0, z ∈ Y → z = 0) :
    ∃ γ, OnCurve Y γ ∧ ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ≠ 0 := by
  induction n with
  | zero => exact (acc (.of_forall fun _ _ => Subsingleton.elim _ _)).elim
  | succ n ih =>
    let axis (t : ℂ) := join ((0:Space n),t)
    have d : Differentiable ℂ axis := join_diff.comp (f := fun t : ℂ => ((0:Space n),t)) (by fun_prop)
    rcases BranchProduct.dichotomy (γ := axis) a join_zero (.of_forall d) with yes|no
    · exact ⟨axis,⟨join_zero,(Eventually.of_forall d).and yes⟩,
        .of_forall fun _ ne eq => ne (congrFun eq 0)⟩
    obtain ⟨A⟩ := prepare mem a (no.mono fun _ h y => by_contra fun ne => h ne y)
    obtain ⟨γ,path,away⟩ := ih A.baseAnalytic (A.origin mem) (A.notIsolated acc)
    obtain ⟨b,lift⟩ := A.lift a path
    refine ⟨_,lift,?_⟩
    have lim : Tendsto (fun t : ℂ => t ^ b.degree) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow b.positive.ne'] using! (continuous_id.pow b.degree).tendsto (0:ℂ)
    filter_upwards [lim.eventually away] with t ht
    intro ne eq
    apply ht (pow_ne_zero _ ne)
    simpa [Cylinder.lifted] using congrArg base eq

def Disc (M : Set (Space n)) (p : Space n) :=
  ∃ γ : ℂ → Space n, γ 0 = p ∧
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ γ t ∧ γ t ∈ M ∧ (t ≠ 0 → γ t ≠ p)

lemma onGerm (a : EquationsAt p Y) (mem : p ∈ Y)
    (acc : ¬ ∀ᶠ z in 𝓝 p, z ∈ Y → z = p)
    (inside : ∀ᶠ z in 𝓝 p, z ∈ Y → z ∈ M) : Disc M p := by
  let f : Space n → Space n := fun z => z + p
  have d : Differentiable ℂ f := by unfold f; fun_prop
  have center : f 0 = p := zero_add _
  have lim : Tendsto f (𝓝 0) (𝓝 p) := by simpa [center] using d.continuous.tendsto 0
  have cut : EquationsAt 0 (f ⁻¹' Y) := by
    obtain ⟨V,F,o,m,D,e⟩ := a
    refine ⟨_,(fun g => g ∘ f) '' F,o.preimage d.continuous,show f 0 ∈ V by rwa [center],?_,?_⟩
    · rintro _ ⟨g,h,rfl⟩
      exact (D g h).comp d.differentiableOn (fun _ h => h)
    · intro z h
      simpa only [mem_preimage,forall_mem_image,Function.comp_apply] using e (f z) h
  have noniso : ¬ ∀ᶠ z in 𝓝 0, z ∈ f ⁻¹' Y → z = 0 := by
    intro h
    have l : Tendsto (fun z => z - p) (𝓝 p) (𝓝 0) := by
      simpa using! (continuous_id.sub (continuous_const (y := p))).tendsto p
    apply acc
    filter_upwards [l.eventually h] with z hz
    exact fun y => sub_eq_zero.mp (hz (show z - p + p ∈ Y by simpa using y))
  obtain ⟨γ,h,b⟩ := select cut (show f 0 ∈ Y by rwa [center]) noniso
  refine ⟨f ∘ γ,by simp [h.1,center],?_⟩
  filter_upwards [h.2,b,h.limit.eventually (lim.eventually inside)] with t ht ne s
  exact ⟨(d _).comp _ ht.1,s ht.2,fun k eq => ne k (add_right_cancel (eq.trans center.symm))⟩


def limitPoints (Y : Set (Space n)) := {p | ¬ ∀ᶠ z in 𝓝 p, z ∈ Y → z = p}

lemma closed (Y : Set (Space n)) : IsClosed (limitPoints Y) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have h : ∀ᶠ z in 𝓝 p, z ∈ Y → z = p := not_not.mp hp
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx
  intro acc
  apply acc
  by_cases e : x = p
  · exact hx.mono fun _ b m => (b m).trans e.symm
  filter_upwards [hx, isClosed_singleton.isOpen_compl.mem_nhds
    (show x ∈ ({p} : Set (Space n))ᶜ from e)] with z b t using fun m => (t (b m)).elim

lemma memClosure (h : p ∈ limitPoints Y) : p ∈ closure Y := by
  by_contra out
  apply h
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds out] with z hz
  exact fun b => (hz (subset_closure b)).elim

/-- A disc through a point of the real locus extends inside a fixed
polarization patch, even when a containing variety is singular. -/
lemma extension {r : Space n × Space n → ℂ} (u : Chapter00.Domain U)
    (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U))
    (reflection : ∀ z ∈ U, (r (z,bar z)).im = 0)
    (eq : ∀ z ∈ U, z ∈ M ↔ r (z,bar z) = 0)
    (m : p ∈ U) (disc : Disc M p) :
    ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ p ∈ limitPoints Y := by
  obtain ⟨γ,c,h⟩ := disc
  have lim : Tendsto γ (𝓝 0) (𝓝 p) := by simpa [c] using h.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨s,pos,b⟩ := Metric.mem_nhds_iff.mp (h.and (lim.eventually (u.1.eventually_mem m)))
  let B := ball (0 : ℂ) s
  have v : Chapter00.Domain B := ⟨isOpen_ball,isConnected_ball pos⟩
  have maps : MapsTo γ B U := fun _ t => (b t).2
  have cross : ∀ z ∈ γ '' B, ∀ q ∈ γ '' B, r (z,bar q) = 0 := by
    rintro z hz _ ⟨t,ht,rfl⟩
    exact (proposition_6_8_4 v d (fun _ i => (b i).1.1.differentiableWithinAt) maps
      (fun _ i => (eq _ (maps i)).mp (b i).1.2.1) ht hz).2
  obtain ⟨a,l,_,k⟩ := theorem_6_8_5_polar u d reflection maps.image_subset cross
  refine ⟨_,a,fun z i => (eq z (k i).1).mpr (k i).2,?_⟩
  intro iso
  obtain ⟨t,ne,tb,e⟩ := (eventually_mem_nhdsWithin.and
    (((isOpen_ball.eventually_mem (mem_ball_self pos : (0:ℂ) ∈ B)).and
      (lim.eventually iso)).filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
  exact (b tb).1.2.2 ne (e (l ⟨_,tb,rfl⟩))


lemma patch {ρ : Space n → ℝ} (h : p198_l20 U (U ∩ M) ρ) (m : p ∈ U) :
    ∃ W ∈ 𝓝 p, IsOpen W ∧ ∀ q ∈ W, Disc M q →
      ∃ Y, Subvariety W Y ∧ Y ⊆ M ∧ q ∈ limitPoints Y := by
  obtain ⟨u,a,eq,_⟩ := h
  obtain ⟨V,r,v,c,d,e,_⟩ := proposition_3_1_5 (f := Complex.ofRealCLM ∘ ρ) u
    fun x t => (Complex.ofRealCLM.analyticAt _).comp (a x t)
  have C : Continuous (fun z : Space n × Space n => (z.1,bar z.2)) :=
    continuous_fst.prodMk ((conjugation _).continuous.comp continuous_snd)
  obtain ⟨s,pos,t⟩ := Metric.mem_nhds_iff.mp
    (((u.1.prod u.1).eventually_mem ⟨m,m⟩).and
      ((C.tendsto (p,p)).eventually (v.1.eventually_mem (c m))))
  let W := ball p s
  have b {x y} (i : x ∈ W) (j : y ∈ W) := t (show (x,y) ∈ ball (p,p) s by
    rw [mem_ball,Prod.dist_eq]; exact max_lt i j)
  have sub : W ⊆ U := fun _ i => (b i i).1.1
  have diff : DifferentiableOn ℂ r (W ×ˢ p198_l25 W) := by
    apply d.differentiableOn.mono
    rintro ⟨x,y⟩ ⟨i,j⟩
    have k : (x,bar (bar y)) ∈ V := (b i j).2
    rwa [show bar (bar y) = y by funext l; simp [bar]] at k
  have val (x) (i : x ∈ W) : r (x,bar x) = ρ x := e (sub i)
  refine ⟨W,ball_mem_nhds _ pos,isOpen_ball,fun _ i =>
    extension ⟨isOpen_ball,isConnected_ball pos⟩ diff (fun x j => by simp [val x j]) ?_ i⟩
  intro x j
  rw [val x j,Complex.ofReal_eq_zero]
  have k := Set.ext_iff.mp eq x
  simpa [sub j] using k

lemma along (h : Disc Y p) : Disc (limitPoints Y) p := by
  obtain ⟨γ,c,path⟩ := h
  obtain ⟨s,pos,b⟩ := Metric.mem_nhds_iff.mp path
  let B := ball (0:ℂ) s
  have v : Chapter00.Domain B := ⟨isOpen_ball,isConnected_ball pos⟩
  have o : (0:ℂ) ∈ B := mem_ball_self pos
  have diff : DifferentiableOn ℂ γ B := fun _ m => (b m).1.differentiableWithinAt
  refine ⟨γ,c,?_⟩
  filter_upwards [v.1.eventually_mem o] with t ht
  refine ⟨(b ht).1,?_,(b ht).2.2⟩
  intro iso
  have constant : γ =ᶠ[𝓝 t] (fun _ => γ t) :=
    ((v.1.eventually_mem ht).and ((b ht).1.continuousAt.eventually iso)).mono
      fun _ i => i.2 (b i.1).2.1
  have e (z) (i : z ∈ B) : γ z = γ t := by
    funext j
    exact extend_germ v (differentiableOn_pi.mp diff j) (differentiableOn_const (γ t j)) ht
      (constant.mono fun _ l => congrFun l j) i
  obtain ⟨z,ne,hz⟩ := (eventually_mem_nhdsWithin.and
    ((v.1.eventually_mem o).filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
  exact (b hz).2.2 ne ((e z hz).trans ((e 0 o).symm.trans c))

def peak (p z : Space n) := ‖euclid n z + euclid n p‖

lemma strict {x : Space n} (le : ‖euclid n x‖ ≤ ‖euclid n p‖) (ne : x ≠ p) :
    peak p x < peak p p := by
  have nz := norm_pos_iff.mpr (sub_ne_zero.mpr ((euclid n).injective.ne ne))
  unfold peak
  have a := parallelogram_law_with_norm ℂ (euclid n x) (euclid n p)
  have b := parallelogram_law_with_norm ℂ (euclid n p) (euclid n p)
  rw [sub_self,norm_zero] at b
  nlinarith [norm_nonneg (euclid n x),norm_nonneg (euclid n p + euclid n p),
    sq_pos_of_pos nz]

lemma noPeak (h : Disc Y p) (q : Space n) (maximal : ∀ᶠ z in 𝓝 p, z ∈ Y → peak q z ≤ peak q p) :
    False := by
  obtain ⟨γ,c,path⟩ := h
  have lim : Tendsto γ (𝓝 0) (𝓝 p) := by simpa [c] using path.self_of_nhds.1.continuousAt.tendsto
  let f := fun t => euclid n (γ t) + euclid n q
  have d : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ f t := path.mono fun _ i =>
    (((euclid n).differentiable _).comp _ i.1).add_const _
  have m : IsLocalMax (norm ∘ f) 0 := by
    filter_upwards [path,lim.eventually maximal] with t ht b
    change peak q (γ t) ≤ peak q (γ 0)
    rw [c]
    exact b ht.2.1
  have eq := Complex.eventually_eq_of_isLocalMax_norm d m
  obtain ⟨t,ne,i,e⟩ := (eventually_mem_nhdsWithin.and
    ((path.and eq).filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
  exact i.2.2 ne (((euclid n).injective (add_right_cancel e)).trans c)


/-- Use the closure of the disc locus when taking the first maximum.
A shifted Euclidean norm has a strict peak there, and its maximum
on the extension's nonisolated points must occur inside the patch. -/
lemma compact (k : IsCompact M)
    (analytic : ∀ p ∈ M, ∃ U ρ, p ∈ U ∧ p198_l20 U (U ∩ M) ρ)
    (h : Disc M p) : False := by
  let S := {x | Disc M x}
  have sub : closure S ⊆ M := by
    apply closure_minimal _ k.isClosed
    rintro x ⟨γ,c,b⟩
    exact c ▸ b.self_of_nhds.2.1
  have compactS := k.of_isClosed_subset isClosed_closure sub
  obtain ⟨a,m,top⟩ := compactS.exists_isMaxOn ⟨p,subset_closure h⟩
    (euclid n).continuous.norm.continuousOn
  obtain ⟨V,ρ,i,d⟩ := analytic a (sub m)
  obtain ⟨W,w,o,extend⟩ := patch d i
  have cont : Continuous (peak a) := by unfold peak; fun_prop
  obtain ⟨q,t,near,bound⟩ : ∃ q ∈ S, q ∈ W ∧ ∀ z ∈ closure S ∩ Wᶜ, peak a z < peak a q := by
    by_cases b : (closure S ∩ Wᶜ).Nonempty
    · obtain ⟨z,⟨l,j⟩,g⟩ := (compactS.inter_right o.isClosed_compl).exists_isMaxOn b
        cont.continuousOn
      have lt := strict (top l) (show z ≠ a from fun e => j (e.symm ▸ mem_of_mem_nhds w))
      obtain ⟨q,⟨u,e⟩,v⟩ := mem_closure_iff_nhds.mp m _
        (inter_mem w (cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds lt)))
      exact ⟨q,v,u,fun _ l => lt_of_le_of_lt (g l) e⟩
    obtain ⟨q,u,v⟩ := mem_closure_iff_nhds.mp m _ w
    exact ⟨q,v,u,fun z l => (b ⟨z,l⟩).elim⟩
  obtain ⟨Y,cut,inside,limit⟩ := extend q near t
  obtain ⟨x,⟨sx,lx⟩,best⟩ := (compactS.inter_right (closed Y)).exists_isMaxOn
    ⟨q,subset_closure t,limit⟩ cont.continuousOn
  have xw : x ∈ W := by
    by_contra out
    exact (bound x ⟨sx,out⟩).not_ge (best ⟨subset_closure t,limit⟩)
  have arc (z) (u : z ∈ W) (l : z ∈ limitPoints Y) : Disc Y z :=
    onGerm (cut.2.2 z u) (p183_l15 cut ⟨u,memClosure l⟩) l (.of_forall fun _ => id)
  refine noPeak (along (arc x xw lx)) a ?_
  filter_upwards [o.eventually_mem xw] with z u
  intro l
  obtain ⟨γ,c,b⟩ := arc z u l
  have s : z ∈ S := ⟨γ,c,b.mono fun _ i => ⟨i.1,inside i.2.1,i.2.2⟩⟩
  exact best ⟨subset_closure s,l⟩

end DiscSelection

/-- Diederich–Fornæss. A compact real-analytic hypersurface
cannot contain a positive-dimensional complex analytic germ. -/
theorem corollary_6_8_6 {n k : ℕ} {M X : Set (Space n)} {p : Space n}
    (compact : IsCompact M)
    (hypersurface : ∀ z ∈ M, ∃ U ρ, z ∈ U ∧ p198_l20 U (U ∩ M) ρ)
    (a : EquationsAt p X) (dim : LocalDimension X p k)
    (inside : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ M) : k = 0 := by
  by_contra ne
  exact DiscSelection.compact compact hypersurface (DiscSelection.onGerm a dim.1
    (fun iso => ne (dim.2.unique (p186_l28 (p185_l20 dim.1 iso)).2)) inside)
abbrev CompactRealAnalyticHypersurface := @corollary_6_8_6


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
