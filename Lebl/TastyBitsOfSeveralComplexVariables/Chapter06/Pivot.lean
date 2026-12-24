import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.TiltedLines
import Mathlib.Data.Set.Card.Arithmetic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Polynomial Metric
open scoped Topology

namespace Pivot
variable {n k : ℕ} {U B : Set (Space n)} {D : Set ℂ}
    {P : Space n → ℂ[X]} {p : Space n} {b c : ℂ}

def chart (p : Space n) (b c : ℂ) (z : Space n × ℂ) :=
  (p + c • z.1,b + c * z.2)

def normalized (P : Space n → ℂ[X]) (p : Space n) (b c : ℂ) (z : Space n × ℂ) :=
  (P (p + c • z.1)).eval (b + c * z.2)

lemma scaled (R : ℂ[X]) (mon : R.Monic) (hc : c ≠ 0) (b t : ℂ) :
    analyticOrderAt (fun z => R.eval (b + c*z)) t = (R.rootMultiplicity (b+c*t) : ℕ∞) := by
  have d : HasDerivAt (fun z : ℂ => b + c*z) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add b
  rw [← p171_l30 R mon.ne_zero]
  exact analyticOrderAt_comp_of_deriv_ne_zero
    (g := fun z => b + c*z) (f := fun z => R.eval z) (by fun_prop) (d.deriv.symm ▸ hc)

/-- Normalize the chosen root to zero and the pivot to height one.
The prepared polynomial inherits generic simplicity by comparing
orders on the affine slices. -/
lemma prepare (poly : WeierstrassPolynomial U k P) (hp : p ∈ U)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    (b : ℂ) (hc : c ≠ 0) :
    ∃ s r : ℝ, ∃ A : Set (Space n), ∃ Q : Space n → ℂ[X],
      0 < s ∧ 0 < r ∧ WeierstrassPolynomial (ball 0 s) ((P p).rootMultiplicity b) Q ∧
      ball 0 s ⊆ closure A ∧ (∀ x ∈ A, (Q x).roots.Nodup) ∧
      ∀ z ∈ ball (0:Space n) s ×ˢ ball (0:ℂ) r,
        (Q z.1).eval z.2 = 0 ↔ normalized P p b c z = 0 := by
  let L := fun x : Space n => p + c • x
  have openL : IsOpenMap L := (isOpenMap_add_left p).comp (isOpenMap_smul₀ hc)
  have near : ∀ᶠ x in 𝓝 0, L x ∈ U :=
    (show Continuous L by unfold L; fun_prop).continuousAt.eventually
      (poly.1.eventually_mem (by simpa [L] using hp : L 0 ∈ U))
  have hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (normalized P p b c) z := by
    have dl : Differentiable ℂ (chart p b c) := by unfold chart; fun_prop
    filter_upwards [(continuous_fst.tendsto (0:Space n × ℂ)).eventually near] with z h
    exact ((weier_diff poly univ).differentiableAt ((poly.1.prod isOpen_univ).mem_nhds
      (show chart p b c z ∈ U ×ˢ univ from ⟨h,trivial⟩))).comp z (dl z)
  have ord : analyticOrderAt (fun w => normalized P p b c (0,w)) 0 =
      ((P p).rootMultiplicity b : ℕ∞) := by
    simpa [normalized] using scaled (P p) (poly.2.2.1 p hp).1 hc b 0
  obtain ⟨s,r,Q,v,sp,rp,dist,confined,dv,e⟩ := theorem_6_2_3 hol ord
  obtain ⟨a,ap,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near (ball_mem_nhds (0:Space n) sp))
  let S := ball (0:Space n) a
  have restrict : WeierstrassPolynomial S ((P p).rootMultiplicity b) Q :=
    ⟨isOpen_ball,mem_ball_self ap,fun x hx => dist.2.2.1 x (sub hx).2,dist.2.2.2.1,
      fun i hi => (dist.2.2.2.2 i hi).mono fun _ hx => (sub hx).2⟩
  refine ⟨a,r,S ∩ L ⁻¹' B,Q,ap,rp,restrict,?_,?_,?_⟩
  · intro x hx
    have m : x ∈ closure (L ⁻¹' B) := openL.preimage_closure_subset_closure_preimage
      (show x ∈ L ⁻¹' closure B from dense (sub hx).1)
    exact mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp m).and_eventually
      (isOpen_ball.eventually_mem hx)).mono fun _ h => ⟨h.2,h.1⟩)
  · rintro x ⟨hx,hb⟩
    have u := (sub hx).2
    apply Multiset.nodup_iff_count_le_one.mpr
    intro w
    by_cases hw : w ∈ (Q x).roots
    · have m := confined x u w hw
      have d : DifferentiableOn ℂ (fun t => v (x,t)) (ball 0 r) :=
        dv.comp (by fun_prop : DifferentiableOn ℂ (fun t : ℂ => (x,t)) (ball 0 r)) fun _ i => ⟨u,i⟩
      have eq : (fun t => normalized P p b c (x,t)) =ᶠ[𝓝 w]
          (fun t => v (x,t)) * (fun t => (Q x).eval t) :=
        (isOpen_ball.eventually_mem m).mono fun t h => (e (x,t) ⟨u,h⟩).2
      have order := analyticOrderAt_congr eq
      rw [analyticOrderAt_mul (d.analyticAt (isOpen_ball.mem_nhds m))
        ((Q x).differentiable.analyticAt w),show analyticOrderAt (fun t => v (x,t)) w = 0
          from analyticOrderAt_eq_zero.mpr (.inr (e (x,w) ⟨u,m⟩).1),
        zero_add,p171_l30 _ (dist.2.2.1 x u).1.ne_zero] at order
      have same := (scaled (P (L x)) (poly.2.2.1 _ (sub hx).1).1 hc b w).symm.trans order
      rw [count_roots,← Nat.cast_injective (R := ℕ∞) same,← count_roots]
      exact Multiset.nodup_iff_count_le_one.mp (simple _ hb) _
    · simp [hw]
  · intro z hz
    obtain ⟨ne,eq⟩ := e z ⟨(sub hz.1).2,hz.2⟩
    rw [eq,mul_eq_zero,or_iff_right ne]


def tilted (P : Space n → ℂ[X]) (p : Space n) (q : ℂ) (z : Space n × ℂ) :=
  (P (p + (q-z.2) • z.1)).eval z.2

def Generic (W : Set (Space n)) := IsOpen W ∧ closure W ∈ 𝓝 (0 : Space n)

lemma inter {V W : Set (Space n)} (v : Generic V) (w : Generic W) : Generic (V ∩ W) := by
  refine ⟨v.1.inter w.1,?_⟩
  filter_upwards [v.2,interior_mem_nhds.mpr w.2] with x hx hy
  apply mem_closure_iff_frequently.mpr
  intro h
  obtain ⟨y,m,a⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((isOpen_interior.eventually_mem hy).and (eventually_eventually_nhds.mpr h))).exists
  exact (mem_closure_iff_frequently.mp (interior_subset a.1))
    (((v.1.eventually_mem m).and a.2).mono fun _ b t => b.2 ⟨b.1,t⟩)

lemma neighborhood {V : Set (Space n)} (h : V ∈ 𝓝 (0:Space n)) :
    Generic (interior V) := ⟨isOpen_interior,mem_of_superset (interior_mem_nhds.mpr h) subset_closure⟩

lemma localCount (poly : WeierstrassPolynomial U k P) (hp : p ∈ U)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    {q : ℂ} (fixed : (P p).eval q = 0) (single : (P p).rootMultiplicity q = 1)
    {T : Set ℂ} (m : T ∈ 𝓝 b) :
    ∃ W : Set (Space n), Generic W ∧ ∀ x ∈ W, ∃ S : Set ℂ,
      S ⊆ zerosAt (tilted P p q) T x ∧ S.Finite ∧ S.ncard = (P p).rootMultiplicity b := by
  by_cases hit : b = q
  · subst b
    refine ⟨univ,⟨isOpen_univ,by simp⟩,fun x _ => ⟨{q},singleton_subset_iff.mpr
      ⟨mem_of_mem_nhds m,by simp [tilted,fixed]⟩,finite_singleton _,by simp [single]⟩⟩
  let c := q-b
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hit)
  obtain ⟨s,r,A,Q,sp,rp,dist,ad,asimple,eq⟩ := prepare poly hp dense simple b hc
  let L := fun w : ℂ => b + c*w
  have lim : Tendsto L (𝓝 0) (𝓝 b) := by simpa [L] using (show Continuous L by unfold L; fun_prop).tendsto 0
  obtain ⟨a,ap,inc⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:ℂ) rp) (lim m))
  obtain ⟨t,W,tp,op,_,cl,count⟩ := exercise_6_6_7_a dist ad asimple
    (ball_mem_nhds (0:ℂ) ap) isBounded_ball
  have uniform : ∀ᶠ x in 𝓝 (0:Space n), ∀ w ∈ closedBall (0:ℂ) a, (1-w) • x ∈ ball 0 s := by
    apply (isCompact_closedBall (0:ℂ) a).eventually_forall_of_forall_eventually
    intro w _
    exact (show Continuous (fun z : Space n × ℂ => (1-z.2) • z.1) by fun_prop).continuousAt.eventually
      (isOpen_ball.eventually_mem (show (1-w) • (0:Space n) ∈ ball 0 s by simpa using sp))
  refine ⟨_,inter (show Generic W from ⟨op,mem_of_superset (ball_mem_nhds _ tp) cl⟩)
    (neighborhood uniform),?_⟩
  rintro x ⟨hx,u⟩
  let Z := {w ∈ ball (0:ℂ) a | (Q ((1-w) • x)).eval w = 0}
  have inj : Function.Injective L := fun _ _ e => mul_left_cancel₀ hc (add_left_cancel e)
  refine ⟨L '' Z,?_,(count x hx).1.image L,(ncard_image_of_injective Z inj).trans (count x hx).2⟩
  rintro _ ⟨w,⟨hw,zero⟩,rfl⟩
  have v := (interior_subset u) w (ball_subset_closedBall hw)
  have value := (eq ((1-w) • x,w) ⟨v,(inc hw).1⟩).mp zero
  refine ⟨(inc hw).2,?_⟩
  change (P (p + (q-L w) • x)).eval (L w) = 0
  rw [show q-L w = c * (1-w) by unfold L c; ring,mul_smul]
  exact value


lemma finiteInter {I : Set ℂ} (finite : I.Finite) (V : ℂ → Set (Space n))
    (gen : ∀ i ∈ I, Generic (V i)) : Generic (⋂ i ∈ I, V i) := by
  induction I, finite using Set.Finite.induction_on with
  | empty => simp [Generic]
  | @insert i I _ _ ih =>
    rw [biInter_insert]
    exact inter (gen i (mem_insert _ _)) (ih fun j hj => gen j (mem_insert_of_mem _ hj))

lemma separate (poly : WeierstrassPolynomial U k P) (hp : p ∈ U)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    {q : ℂ} (fixed : (P p).eval q = 0) (single : (P p).rootMultiplicity q = 1)
    (o : IsOpen D) (inside : ∀ b ∈ (P p).roots, b ∈ D) :
    ∃ W : Set (Space n), Generic W ∧ ∀ x ∈ W, (zerosAt (tilted P p q) D x).Finite →
      k ≤ (zerosAt (tilted P p q) D x).ncard := by
  classical
  let I : Set ℂ := ↑(P p).roots.toFinset
  have fin : I.Finite := Finset.finite_toSet _
  obtain ⟨T,t,dis⟩ := fin.t2_separation
  have small (b) (hb : b ∈ I) : T b ∩ D ∈ 𝓝 b :=
    inter_mem ((t b).2.mem_nhds (t b).1)
      (o.mem_nhds (inside b (Multiset.mem_toFinset.mp hb)))
  choose! W gen count using fun b hb => localCount poly hp dense simple fixed single (small b hb)
  refine ⟨_,finiteInter fin W gen,?_⟩
  intro x hx finite
  choose! S sub bounded num using fun b hb => count b hb x (mem_iInter₂.mp hx b hb)
  have apart : I.PairwiseDisjoint S := fun b i a j ne =>
    (dis i j ne).mono (fun _ h => (sub b i h).1.1) (fun _ h => (sub a j h).1.1)
  have inc : (⋃ b ∈ I, S b) ⊆ zerosAt (tilted P p q) D x := by
    intro z hz
    obtain ⟨b,i,h⟩ := mem_iUnion₂.mp hz
    exact ⟨(sub b i h).1.2,(sub b i h).2⟩
  apply le_trans _ (ncard_le_ncard inc finite)
  rw [fin.ncard_biUnion bounded apart,finsum_mem_eq_finite_toFinset_sum _ fin]
  have same : fin.toFinset = (P p).roots.toFinset := by ext; simp [I]
  rw [same]
  have card := Multiset.toFinset_sum_count_eq (P p).roots
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,(poly.2.2.1 p hp).2] at card
  exact le_of_eq (card.symm.trans (Finset.sum_congr rfl fun b hb => by
    rw [num b hb,count_roots]))


lemma upper (poly : WeierstrassPolynomial U k P) (hp : p ∈ U) (q : ℂ)
    (d : Chapter00.Domain D) (bounded : Bornology.IsBounded D)
    (inside : ∀ b ∈ (P p).roots, b ∈ D) :
    ∀ᶠ x in 𝓝 (0:Space n), (∀ w ∈ closure D, p + (q-w) • x ∈ U) ∧
      (zerosAt (tilted P p q) D x).Finite ∧ (zerosAt (tilted P p q) D x).ncard ≤ k := by
  classical
  let L := fun z : Space n × ℂ => (p + (q-z.2) • z.1,z.2)
  let F := tilted P p q
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have hol (z) (h : (L z).1 ∈ U) : DifferentiableAt ℂ F z :=
    ((weier_diff poly univ).differentiableAt
      ((poly.1.prod isOpen_univ).mem_nhds ⟨h,trivial⟩)).comp z (dl z)
  have center (w) : F (0,w) = (P p).eval w := by simp [F,tilted]
  have near : ∀ᶠ x in 𝓝 (0:Space n), ∀ w ∈ closure D, (L (x,w)).1 ∈ U := by
    apply bounded.isCompact_closure.eventually_forall_of_forall_eventually
    intro w _
    exact dl.continuous.fst.continuousAt.eventually
      (poly.1.eventually_mem (show (L (0,w)).1 ∈ U by simpa [L] using hp))
  have off : ∀ᶠ x in 𝓝 (0:Space n), ∀ w ∈ frontier D, F (x,w) ≠ 0 := by
    apply (bounded.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).eventually_forall_of_forall_eventually
    intro w hw
    apply (hol (0,w) (by simpa [L] using hp)).continuousAt.eventually_ne
    rw [center]
    intro z
    exact hw.2 (d.1.interior_eq.symm ▸ inside w
      ((mem_roots (poly.2.2.1 _ hp).1.ne_zero).mpr z))
  obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.mp (near.and off)
  let V := ball (0:Space n) s
  have v : Chapter00.Domain V := ⟨isOpen_ball,isConnected_ball sp⟩
  have diff : DifferentiableOn ℂ F (V ×ˢ D) :=
    fun z h => (hol z ((small h.1).1 _ (subset_closure h.2))).differentiableWithinAt
  have face : ∀ x ∈ V, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros V D F) := by
    intro x hx t ht mem
    have cont := (hol (x,t) ((small hx).1 _ (frontier_subset_closure ht))).continuousAt
    exact (mem_closure_iff_frequently.mp mem)
      ((cont.eventually_ne ((small hx).2 t ht)).mono fun _ ne h => ne h.2)
  obtain ⟨Q,l,_,all⟩ := p178_l36 v d bounded diff face
  have mon := (poly.2.2.1 p hp).1
  have original : FiberPolynomial F D 0 (P p) := by
    refine ⟨mon,fun w => ?_,fun w _ => ?_⟩
    · rw [center]
      exact ⟨fun h => ⟨inside w h,(mem_roots mon.ne_zero).mp h⟩,
        fun h => (mem_roots mon.ne_zero).mpr h.2⟩
    · rw [funext center,p171_l30 _ mon.ne_zero]
  have card := (all 0 (mem_ball_self sp)).2
  rw [(all 0 (mem_ball_self sp)).1.unique original,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(poly.2.2.1 _ hp).2] at card
  filter_upwards [ball_mem_nhds (0:Space n) sp] with x hx
  have eq : zerosAt F D x = ((Q x).roots.toFinset : Set ℂ) := by
    ext w
    rw [Finset.mem_coe,Multiset.mem_toFinset,(all x hx).1.roots]
    rfl
  refine ⟨(small hx).1,?_⟩
  rw [eq,ncard_coe_finset,card,← (all x hx).2]
  exact ⟨Finset.finite_toSet _,Multiset.toFinset_card_le _⟩
end Pivot

/-- For each other root straighten and rescale its own family
of tilted lines. Intersect the finitely many dense open sets
of good tilts. The fixed simple intersection supplies one root. -/
theorem exercise_6_6_7_b {n k : ℕ} {U B : Set (Space n)} {D : Set ℂ}
    {P : Space n → ℂ[X]} {p : Space n} {q : ℂ}
    (poly : WeierstrassPolynomial U k P) (hp : p ∈ U)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    (fixed : (P p).eval q = 0) (single : (P p).rootMultiplicity q = 1)
    (d : Chapter00.Domain D) (bounded : Bornology.IsBounded D)
    (inside : ∀ b ∈ (P p).roots, b ∈ D) :
    ∃ r : ℝ, ∃ W : Set (Space n), 0 < r ∧ IsOpen W ∧ W ⊆ ball 0 r ∧
      ball 0 r ⊆ closure W ∧ ∀ x ∈ W,
        (∀ w ∈ closure D, p + (q-w) • x ∈ U) ∧
        let Z := {w ∈ D | (P (p + (q-w) • x)).eval w = 0}
        Z.Finite ∧ Z.ncard = k := by
  obtain ⟨V,gen,count⟩ := Pivot.separate poly hp dense simple fixed single d.1 inside
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem gen.2 (Pivot.upper poly hp q d bounded inside))
  refine ⟨r,ball 0 r ∩ V,pos,isOpen_ball.inter gen.1,inter_subset_left,?_,?_⟩
  · intro x hx
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp (sub hx).1).and_eventually
      (isOpen_ball.eventually_mem hx)).mono fun _ h => ⟨h.2,h.1⟩
  rintro x ⟨hx,m⟩
  obtain ⟨dom,fin,le⟩ := (sub hx).2
  exact ⟨dom,fin,le_antisymm le (count x m fin)⟩
abbrev SimultaneousGenericTilts := @exercise_6_6_7_b


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
