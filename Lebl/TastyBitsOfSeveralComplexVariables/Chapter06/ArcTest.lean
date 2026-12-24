import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RootTuples
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PuiseuxTheorem
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GermWitness

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Metric SheetSelection FiniteProjection BranchProduct
open scoped Topology

namespace DiscChains
variable {n k : ℕ} {Y : Set (Space (n+1))} {x : Space n} {t : ℂ}

/-- Local constancy tested along every analytic arc through a point. -/
def ArcTest (X : Set (Space n)) (P : Space n → Prop) (x : Space n) :=
  ∀ γ : ℂ → Space n, γ 0 = x → (∀ᶠ u in 𝓝 0, DifferentiableAt ℂ γ u ∧ γ u ∈ X) →
    ∀ᶠ u in 𝓝 0, P (γ u) ↔ P x

lemma pull {Z : Set (Space n)} {f : Space k → Space n}
    (a : EquationsAt (f 0) Z) (d : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ f w) :
    EquationsAt 0 (f ⁻¹' Z) := by
  obtain ⟨V,F,o,m,D,e⟩ := a
  obtain ⟨W,s,w,i⟩ := _root_.mem_nhds_iff.mp
    (d.and (d.self_of_nhds.continuousAt.eventually (o.eventually_mem m)))
  refine ⟨W,(fun g => g ∘ f) '' F,w,i,?_,?_⟩
  · rintro _ ⟨g,r,rfl⟩
    exact (D _ r).comp (fun _ h => (s h).1.differentiableWithinAt) (fun _ h => (s h).2)
  · intro z j
    simpa only [mem_preimage,forall_mem_image,Function.comp_apply] using e _ (s j).2

lemma plane {Z : Set (Space 2)} {P : Space 2 → Prop} (a : EquationsAt 0 Z)
    (m : 0 ∈ Z) (iso : ∀ᶠ s in 𝓝 (0:ℂ), join ((0:Space 1),s) ∈ Z → s = 0)
    (test : ArcTest Z P 0) : ∀ᶠ z in 𝓝 (0:Space 2), z ∈ Z → (P z ↔ P 0) := by
  obtain ⟨_,f,i,d,cut,_,ne⟩ := FiniteProjection.vertical m a iso
  have lim : Tendsto (fun t : ℂ => ((0:Space 1),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hol : AnalyticAt ℂ (fun t => f i (0,t)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((lim.eventually (d i)).mono fun _ h => h.comp _ (by fun_prop))
  obtain ⟨k,v,p,dv,e⟩ := hol.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  obtain ⟨ι,fin,B,eq⟩ := verticalOrder (d i)
    (hol.analyticOrderAt_eq_natCast.mpr ⟨v,p,dv,e⟩)
  have each (j) : ∀ᶠ u in 𝓝 0, FiniteProjection.join ((B j).chart u) ∈ Z →
      (P (FiniteProjection.join ((B j).chart u)) ↔ P 0) := by
    let g := (@FiniteProjection.join 1) ∘ (B j).chart
    have c : g 0 = 0 := by simp only [g,Function.comp_apply,Branch.center]; exact join_zero
    have diff : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u :=
      (B j).differentiable.mono fun _ r => (join_diff _).comp _ r
    rcases dichotomy a c diff with yes|no
    · exact (test _ c (diff.and yes)).mono fun _ h _ => h
    filter_upwards [no] with u hu
    intro y
    have t : u = 0 := by_contra fun b => hu b y
    change P (g u) ↔ _
    rw [t,c]
  filter_upwards [split_lim.eventually cut,split_lim.eventually eq,
    split_lim.eventually (eventually_all.mpr fun j => (B j).small (each j))] with z l h b
  intro m
  obtain ⟨j,s,t⟩ := h.mp (l.mp (by simpa [FiniteProjection.join] using m) i)
  have w := b j s t
  rw [t] at w
  simpa [FiniteProjection.join] using w (by simpa [FiniteProjection.join] using m)

lemma along {δ : ℂ → Space n} {P : Space (n+1) → Prop}
    (d : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ δ u)
    (a : EquationsAt (join (δ 0,t)) Y)
    (iso : ∀ᶠ s in 𝓝 t, join (δ 0,s) ∈ Y → s = t)
    (test : ArcTest Y P (join (δ 0,t))) :
    ∀ᶠ w in 𝓝 ((0:ℂ),t), join (δ w.1,w.2) ∈ Y →
      join (δ 0,t) ∈ Y ∧ (P (join (δ w.1,w.2)) ↔ P (join (δ 0,t))) := by
  let g := fun z : Space 2 => join (δ (z 1),z 0+t)
  have c : g 0 = join (δ 0,t) := by simp [g]
  have diff : ∀ᶠ z in 𝓝 (0:Space 2), DifferentiableAt ℂ g z := by
    filter_upwards [(continuous_apply 1).continuousAt.eventually d] with z hz
    exact (join_diff _).comp _ ((hz.comp z (differentiableAt_pi.mp differentiableAt_id 1)).prodMk
      ((differentiableAt_pi.mp differentiableAt_id 0).add_const _))
  have b : EquationsAt 0 (g ⁻¹' Y) := pull (by rwa [c]) diff
  have near : ∀ᶠ z in 𝓝 (0:Space 2), g z ∈ Y → g 0 ∈ Y ∧ (P (g z) ↔ P (g 0)) := by
    by_cases mem : g 0 ∈ Y
    case neg =>
      obtain ⟨V,F,o,i,D,e⟩ := b
      have h : 0 ∉ g ⁻¹' Y := mem
      rw [e _ i] at h
      push Not at h
      obtain ⟨f,j,nz⟩ := h
      filter_upwards [o.eventually_mem i,((D f j).differentiableAt
        (o.mem_nhds i)).continuousAt.eventually_ne nz] with z hz ne
      exact fun y => (ne ((e z hz).mp y f j)).elim
    have vertical : ∀ᶠ s in 𝓝 (0:ℂ), join ((0:Space 1),s) ∈ g ⁻¹' Y → s = 0 := by
      have lt : Tendsto (fun s : ℂ => s+t) (𝓝 0) (𝓝 t) := by
        simpa using! (continuous_id.add (continuous_const (y := t))).tendsto (0:ℂ)
      filter_upwards [lt.eventually iso] with s h
      intro m
      exact add_right_cancel ((h m).trans (zero_add t).symm)
    have arcs : ArcTest (g ⁻¹' Y) (P ∘ g) 0 := by
      intro γ z path
      have l : Tendsto γ (𝓝 0) (𝓝 0) := by simpa [z] using path.self_of_nhds.1.continuousAt.tendsto
      rw [← c] at test
      exact test (g ∘ γ) (by simp [z]) ((path.and (l.eventually diff)).mono fun _ h =>
        ⟨h.2.comp _ h.1.1,h.1.2⟩)
    exact (plane b mem vertical arcs).mono fun _ e i => ⟨mem,e i⟩
  let f := fun w : ℂ × ℂ => join ((fun _ : Fin 1 => w.1),w.2-t)
  have co : Continuous f := join_diff.continuous.comp (f := fun w : ℂ × ℂ =>
    ((fun _ : Fin 1 => w.1),w.2-t)) (by fun_prop)
  have lt : Tendsto f (𝓝 (0,t)) (𝓝 0) := by
    simpa [show f (0,t) = 0 by unfold f; rw [sub_self]; exact join_zero] using co.tendsto (0,t)
  filter_upwards [lt.eventually near] with w h
  have eq : g (f w) = join (δ w.1,w.2) := by
    change join (δ w.1,w.2-t+t) = _
    rw [sub_add_cancel]
  rwa [eq,c] at h


open RootTuples Polynomial

/-- All actual points in a prepared fiber pass the same test. -/
def allGood (A : Cylinder Y) (P : Space (n+1) → Prop) (x : Space n) :=
  ∀ t, (A.poly x).eval t = 0 → join (x,t) ∈ Y → P (join (x,t))

variable {P : Space (n+1) → Prop} (A : Cylinder Y)

def Patch (x : Space n) (P : Space (n+1) → Prop) :=
  x ∈ A.domain ∧ ∀ t, (A.poly x).eval t = 0 →
    ‖t‖ < 1 ∧ EquationsAt (join (x,t)) Y ∧ ArcTest Y P (join (x,t)) ∧
    ∀ᶠ s in 𝓝 t, join (x,s) ∈ Y → s = t

lemma patch (a : EquationsAt 0 Y) (h : ∀ᶠ z in 𝓝 0, ArcTest Y P z) :
    ∀ᶠ x in 𝓝 0, Patch A x P := by
  have tiny : ∀ᶠ u : Space n × ℂ in 𝓝 0, u.2 ∈ ball (0:ℂ) 1 :=
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self one_pos))
  have near := tiny.and ((join_lim.eventually ((LocalElimination.around a).and h)).and
    (eventually_eventually_nhds.mpr A.equations))
  filter_upwards [A.distinguished.1.eventually_mem A.distinguished.2.1,A.small near] with x hx b
  refine ⟨hx,?_⟩
  intro t root
  obtain ⟨r,⟨g,d⟩,eq⟩ := b t root
  refine ⟨mem_ball_zero_iff.mp r,g,d,?_⟩
  let F := ((A.poly x).roots.toFinset : Set ℂ) \ {t}
  have avoid : Fᶜ ∈ 𝓝 t := ((Finset.finite_toSet _).sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
    (by simp)
  have lim : Tendsto (fun u : ℂ => (x,u)) (𝓝 t) (𝓝 (x,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [avoid,lim.eventually eq] with u out e
  intro m
  exact by_contra fun ne => out ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (A.distinguished.2.2.1 _ hx).1.ne_zero).mpr (e.mp m).1),ne⟩

variable {δ : ℂ → Space n}

lemma limitRoot (d : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ δ u) (b : Patch A (δ 0) P) (s : ℂ) :
    ∀ᶠ w in 𝓝 ((0:ℂ),s), (A.poly (δ w.1)).eval w.2 = 0 → join (δ w.1,w.2) ∈ Y →
      (A.poly (δ 0)).eval s = 0 ∧ join (δ 0,s) ∈ Y ∧
        (P (join (δ w.1,w.2)) ↔ P (join (δ 0,s))) := by
  by_cases h : (A.poly (δ 0)).eval s = 0
  · obtain ⟨_,a,t,i⟩ := b.2 s h
    exact (along d a i t).mono fun _ w _ m => ⟨h,w m⟩
  have l : ContinuousAt (fun w : ℂ × ℂ => (δ w.1,w.2)) (0,s) :=
    (d.self_of_nhds.continuousAt.tendsto.comp (continuous_fst.tendsto ((0:ℂ),s))).prodMk_nhds (continuous_snd.tendsto (0,s))
  have cont : ContinuousAt (fun u : Space n × ℂ => (A.poly u.1).eval u.2) (δ 0,s) :=
    (weier_diff A.distinguished univ).continuousOn.continuousAt
      ((A.distinguished.1.prod isOpen_univ).mem_nhds ⟨b.1,trivial⟩)
  exact (l.eventually (cont.eventually_ne h)).mono fun _ ne e => (ne e).elim

lemma limitLabels (d : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ δ u) (b : Patch A (δ 0) P)
    (y : Space A.degree) :
    ∀ᶠ w in 𝓝 ((0:ℂ),y), labels A.poly (δ w.1) w.2 → labels A.poly (δ 0) y := by
  by_cases e : labels A.poly (δ 0) y
  · exact .of_forall fun _ _ => e
  unfold labels at e
  push Not at e
  obtain ⟨t,ne⟩ := e
  have l : ContinuousAt (fun w : ℂ × Space A.degree => (δ w.1,t)) (0,y) :=
    (d.self_of_nhds.continuousAt.tendsto.comp (continuous_fst.tendsto ((0:ℂ),y))).prodMk_nhds tendsto_const_nhds
  have c : ContinuousAt (fun u : Space n × ℂ => (A.poly u.1).eval u.2) (δ 0,t) :=
    (weier_diff A.distinguished univ).continuousOn.continuousAt
      ((A.distinguished.1.prod isOpen_univ).mem_nhds ⟨b.1,trivial⟩)
  have p : Continuous (fun w : ℂ × Space A.degree => ∏ i, (t - w.2 i)) :=
    continuous_finsetProd _ fun _ _ => by fun_prop
  have nz := ((c.tendsto.comp l.tendsto).sub (p.tendsto (0,y))).eventually (eventually_ne_nhds (sub_ne_zero.mpr ne))
  exact nz.mono fun _ n e => (n (sub_eq_zero.mpr (e t))).elim


lemma goodLimit (d : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ δ u)
    (b : ∀ᶠ u in 𝓝 0, Patch A (δ u) P) (g : allGood A P (δ 0)) :
    ∀ᶠ u in 𝓝 0, allGood A P (δ u) := by
  have near : ∀ᶠ u in 𝓝 0, ∀ s ∈ closedBall (0:ℂ) 1, (A.poly (δ u)).eval s = 0 →
      join (δ u,s) ∈ Y → P (join (δ u,s)) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro s _
    filter_upwards [limitRoot A d b.self_of_nhds s] with w e
    intro r m
    obtain ⟨r',m',iff⟩ := e r m
    exact iff.mpr (g _ r' m')
  filter_upwards [near,b] with u f patchAt
  exact fun t rt => f t (mem_closedBall_zero_iff.mpr (patchAt.2 _ rt).1.le) rt

lemma badLimit {j : ℕ} (d : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ δ u)
    (b : Patch A (δ 0) P) (g : ¬ allGood A P (δ 0)) (few : δ 0 ∉ level A (j+1))
    (I : Finset (Fin A.degree)) (hI : j ≤ I.card) :
    ∀ᶠ u in 𝓝 0, ∀ y ∈ closedBall (0:Space A.degree) 1,
      (δ u,y) ∈ marked A.poly Y I → ¬allGood A P (δ u) := by
  unfold allGood at g
  push Not at g
  obtain ⟨s,r,m,np⟩ := g
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro y _
  have lim (i : Fin A.degree) : ContinuousAt (fun w : ℂ × Space A.degree => (w.1,w.2 i)) (0,y) :=
    by fun_prop
  filter_upwards [limitLabels A d b y,eventually_all.mpr fun i =>
    (lim i).eventually (limitRoot A d b (y i))] with w old roots
  intro mark good
  have labelsAt := old mark.1
  have ok (i : Fin A.degree) (hi : i ∈ I) :
      join (δ 0,y i) ∈ Y ∧ P (join (δ 0,y i)) := by
    have rt := (RootTuples.root mark.1 _).mpr ⟨i,rfl⟩
    obtain ⟨_,mem,agree⟩ := roots i rt (mark.2 i hi)
    exact ⟨mem,agree.mp (good _ rt (mark.2 i hi))⟩
  obtain ⟨i,hi⟩ := (RootTuples.root labelsAt s).mp r
  have outside : i ∉ I := fun h => np (by simpa [hi] using (ok i h).2)
  apply few
  refine ⟨insert i I,by rw [Finset.card_insert_of_notMem outside]; omega,y,labelsAt,?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hin
  · simpa [hi] using m
  · exact (ok k hin).1


/-- A change in the truth of the fiber predicate along an arc in the
j-th level would give an additional marked position at its center. -/
lemma descend {j : ℕ} (a : EquationsAt 0 Y) (h : ∀ᶠ z in 𝓝 0, ArcTest Y P z)
    (more : ∀ᶠ x in 𝓝 0, x ∈ level A (j+1) → allGood A P x) :
    ∀ᶠ x in 𝓝 0, ArcTest (level A j) (allGood A P) x := by
  filter_upwards [eventually_eventually_nhds.mpr (patch A a h),more] with x near f
  rintro δ rfl hyp
  have d := hyp.mono fun _ t => t.1
  have b := d.self_of_nhds.continuousAt.eventually near
  by_cases g : allGood A P (δ 0)
  · exact (goodLimit A d b g).mono fun _ q => iff_of_true q g
  have step (I : Finset (Fin A.degree)) : ∀ᶠ u in 𝓝 0, j ≤ I.card →
      ∀ y ∈ closedBall (0:Space A.degree) 1,
      (δ u,y) ∈ marked A.poly Y I → ¬allGood A P (δ u) := by
    by_cases m : j ≤ I.card
    · exact (badLimit A d b.self_of_nhds g (mt f g) I m).mono fun _ e _ => e
    · exact .of_forall fun _ r => (m r).elim
  filter_upwards [eventually_all.mpr step,hyp,b] with u e m domain
  obtain ⟨I,card,y,mark⟩ := m.2
  apply iff_of_false _ g
  apply e I card y _ mark
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (domain.2 _ ((RootTuples.root mark.1 _).mpr ⟨i,rfl⟩)).1.le

def Criterion (n : ℕ) := ∀ (X : Set (Space n)) (P : Space n → Prop),
  EquationsAt 0 X → 0 ∈ X → (∀ᶠ z in 𝓝 0, ArcTest X P z) → P 0 →
    ∀ᶠ z in 𝓝 0, z ∈ X → P z

include A in
lemma onCylinder (ih : Criterion n) (a : EquationsAt 0 Y) (m : 0 ∈ Y)
    (h : ∀ᶠ z in 𝓝 0, ArcTest Y P z) (p : P 0) :
    ∀ᶠ z in 𝓝 0, z ∈ Y → P z := by
  have good : allGood A P 0 := by
    intro t rt _
    rw [A.distinguished.2.2.2.1,eval_pow,eval_X] at rt
    have zero := eq_zero_of_pow_eq_zero rt
    simpa [zero] using p
  let valid (j : ℕ) := ∀ᶠ x in 𝓝 0, x ∈ level A j → allGood A P x
  have down (j : ℕ) (s : valid (j+1)) : valid j := by
    by_cases hj : j ≤ A.degree
    · exact ih _ _ (RootTuples.analytic A a m j) (origin A m hj) (descend A a h s) good
    · refine .of_forall fun x hx => ?_
      obtain ⟨I,card,_⟩ := hx
      exact (hj (card.trans (by simpa using Finset.card_le_univ I))).elim
  have every (l : ℕ) (j : ℕ) (bound : A.degree < j+l) : valid j := by
    induction l generalizing j with
    | zero =>
      refine .of_forall fun x hx => ?_
      obtain ⟨I,card,_⟩ := hx
      have : j ≤ A.degree := card.trans (by simpa using Finset.card_le_univ I)
      omega
    | succ l ih' => exact down _ (ih' _ (by omega))
  have all : ∀ᶠ x in 𝓝 0, allGood A P x := by
    filter_upwards [every (A.degree+1) 0 (by omega),patch A a h] with x hx b
    obtain ⟨mon,deg⟩ := A.distinguished.2.2.1 _ b.1
    obtain ⟨y,e⟩ := RootTuples.enumerate _ mon deg
    exact hx ⟨∅,by simp,y,e,by simp⟩
  have lift : ∀ᶠ w : Space n × ℂ in 𝓝 0, join w ∈ Y → P (join w) := by
    filter_upwards [continuous_fst.continuousAt.eventually all,A.equations] with w ok eq
    exact fun q => ok _ (eq.mp q).1 q
  have lim : Tendsto (@AdaptedCylinder.split n) (𝓝 0) (𝓝 0) := by
    simpa [show @AdaptedCylinder.split n 0 = 0 from Prod.ext (map_zero _) rfl] using
      (@AdaptedCylinder.split_diff n).continuous.tendsto 0
  filter_upwards [lim.eventually lift] with z hz
  simpa [AdaptedCylinder.split] using hz


lemma interiorCase {X : Set (Space n)} {Q : Space n → Prop} (full : X ∈ 𝓝 0)
    (h : ∀ᶠ z in 𝓝 0, ArcTest X Q z) (p : Q 0) : ∀ᶠ z in 𝓝 0, Q z := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (h.and (show ∀ᶠ z in 𝓝 0, z ∈ X from full))
  filter_upwards [ball_mem_nhds (0:Space n) (half_pos pos)] with z small
  let D := ball (0:ℂ) 2
  have ok (t : ℂ) (ht : t ∈ D) : ArcTest X Q (t • z) ∧ t • z ∈ X := by
    apply sub
    rw [mem_ball_zero_iff,norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le
      (norm_nonneg _)) (by linarith [mem_ball_zero_iff.mp small])
  have step (t : ℂ) (ht : t ∈ D) : ∀ᶠ s in 𝓝[D] t, Q (t • z) ↔ Q (s • z) := by
    have lim : Tendsto (fun s : ℂ => s + t) (𝓝 0) (𝓝 t) := by
      simpa using! (continuous_id.add (continuous_const (y := t))).tendsto (0:ℂ)
    have test := (ok t ht).1 (fun s => (s+t) • z) (by simp)
      ((lim.eventually (isOpen_ball.eventually_mem ht)).mono fun s e =>
        ⟨by fun_prop,(ok _ e).2⟩)
    have back : Tendsto (fun s : ℂ => s - t) (𝓝 t) (𝓝 0) := by
      simpa using! (continuous_id.sub (continuous_const (y := t))).tendsto t
    filter_upwards [(back.eventually test).filter_mono nhdsWithin_le_nhds] with s e
    simpa using e.symm
  have a : (0:ℂ) ∈ D := mem_ball_self (by norm_num)
  have b : (1:ℂ) ∈ D := by norm_num [D,mem_ball_zero_iff]
  have e := isPreconnected_ball.induction₂ (fun s t => Q (s • z) ↔ Q (t • z)) step
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) a b
  simpa using e.mp (by simpa using p)

lemma reparametrize {X : Set (Space n)} {Q : Space n → Prop}
    (T : Space k → Space n) (d : Differentiable ℂ T) {z : Space k} (h : ArcTest X Q (T z)) :
    ArcTest (T ⁻¹' X) (Q ∘ T) z := by
  rintro γ rfl hyp
  exact h (T ∘ γ) rfl (hyp.mono fun _ e => ⟨(d _).comp _ e.1,e.2⟩)

lemma criterion (n : ℕ) : Criterion n := by
  induction n with
  | zero =>
    intro X Q _ _ _ p
    exact .of_forall fun z _ => by rwa [Subsingleton.elim z 0]
  | succ n ih =>
    intro X Q a m h p
    by_cases proper : X ∈ 𝓝 0
    · exact (interiorCase proper h p).mono fun _ e _ => e
    obtain ⟨f,eq,ne⟩ := AdaptedCylinder.equationAtBoundary a proper
    obtain ⟨A,_,_,_,⟨L,e⟩,k',_,ord⟩ := AdaptedCylinder.coordinates
      (eq.mono fun _ i => i.1) (eq.self_of_nhds.2 m) ne
    have same : (A : Space n × ℂ → Space (n+1)) = L := funext fun z => (e z).trans (zero_add _)
    rw [same] at ord
    let axis := fun t : ℂ => L (0,t)
    have diff : Differentiable ℂ axis := by unfold axis; fun_prop
    have l : Tendsto axis (𝓝 0) (𝓝 0) := by simpa [axis,Prod.mk_zero_zero] using diff.continuous.tendsto 0
    have an : AnalyticAt ℂ (f ∘ axis) 0 :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((l.eventually eq).mono fun _ t => t.1.comp _ (diff _))
    have away := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun i => by
      have t := analyticOrderAt_eq_top.mpr i
      change analyticOrderAt (fun w => f (L (0,w))) 0 = ⊤ at t
      rw [ord] at t
      exact ENat.coe_ne_top _ t)
    have iso : ∀ᶠ t in 𝓝 (0:ℂ), L (0,t) ∈ X → t = 0 := by
      filter_upwards [eventually_nhdsWithin_iff.mp away,l.eventually eq] with t nz j
      exact fun y => by_contra fun r => nz r (j.2 y)
    let T := AdaptedCylinder.split.trans L.toEquiv
    let Y := T ⁻¹' X
    have center : T 0 = 0 := by
      change L (AdaptedCylinder.split 0) = 0
      rw [show @AdaptedCylinder.split n 0 = 0 from Prod.ext (map_zero _) rfl,map_zero]
    have d : Differentiable ℂ T := L.differentiable.comp AdaptedCylinder.split_diff
    have di : Differentiable ℂ T.symm := join_diff.comp L.symm.differentiable
    have b : EquationsAt 0 Y := LocalElimination.pull (by rwa [center]) d
    have member : 0 ∈ Y := show T 0 ∈ X by rwa [center]
    have lim : Tendsto T (𝓝 0) (𝓝 0) := by simpa [center] using d.continuous.tendsto 0
    have vertical : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0 := by
      simpa [Y,T,FiniteProjection.join] using iso
    obtain ⟨C⟩ := prepare member b vertical
    have ok : ∀ᶠ z in 𝓝 0, ArcTest Y (Q ∘ T) z :=
      (lim.eventually h).mono fun _ e => reparametrize T d e
    have valid := onCylinder C ih b member ok (by simpa [center] using p)
    have back : Tendsto T.symm (𝓝 0) (𝓝 0) := by
      simpa [T.symm_apply_eq.mpr center.symm] using di.continuous.tendsto 0
    filter_upwards [back.eventually valid] with z e
    simpa [Y] using e

end DiscChains


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
