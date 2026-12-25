import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AnalyticPieces

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 SimultaneousPreparation
open scoped Topology
namespace PureEnvelope
variable {n k d m : ℕ} {U : Set (Space k)} {V : Set (Space k)}
    {P : Space k → Polynomial ℂ} {D : Set ℂ}

/-- A holomorphic selection with local uniqueness among the distinct
roots, even if the selected root has multiplicity greater than one. -/
def Branch (P : Space k → Polynomial ℂ) (V : Set (Space k)) (D : Set ℂ) :=
  ∃ b : Space k → ℂ, DifferentiableOn ℂ b V ∧ MapsTo b V D ∧
    ∀ x ∈ V, ∀ᶠ y in 𝓝 (x,b x), (P y.1).eval y.2 = 0 ↔ y.2 = b y.1

/-- At a point maximizing the number of distinct roots, lower
semicontinuity makes that number locally constant. -/
lemma branch (poly : WeierstrassPolynomial U d P) (op : IsOpen D)
    (o : IsOpen V) (ne : V.Nonempty) (sub : V ⊆ U)
    (roots : ∀ x ∈ V, ∃ t ∈ D, (P x).eval t = 0) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ Branch P W D := by
  classical
  let F := fun z : Space k × ℂ => (P z.1).eval z.2
  let c (x) := (zerosAt F D x).ncard
  have inc (x) (m : x ∈ V) : zerosAt F D x ⊆ ((P x).roots.toFinset : Set ℂ) :=
    fun t j => Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (poly.2.2.1 _ (sub m)).1.ne_zero).mpr j.2)
  have fin (x) (m : x ∈ V) := (Finset.finite_toSet _).subset (inc x m)
  have bounded : BddAbove (c '' V) := by
    refine ⟨d,?_⟩
    rintro _ ⟨x,j,rfl⟩
    have h := ncard_le_ncard (inc x j) (Finset.finite_toSet _)
    rw [ncard_coe_finset] at h
    exact h.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq (poly.2.2.1 _ (sub j)).2))
  obtain ⟨_,⟨x,j,rfl⟩,max⟩ := bounded.exists_isGreatest_of_nonempty (ne.image c)
  have hol : DifferentiableOn ℂ F (V ×ˢ D) :=
    (weier_diff poly D).mono (Set.prod_mono sub Subset.rfl)
  let A := {y ∈ V | c x ≤ c y}
  have openA : IsOpen A := p179_l03_open o op hol fin (c x)
  have count (y) (b : y ∈ A) : (zerosAt F D y).Finite ∧ c y = c x :=
    ⟨fin y b.1,le_antisymm (max (mem_image_of_mem c b.1)) b.2⟩
  obtain ⟨W,T,α,_,_,domain,i,small,_,eq,data⟩ := exercise_6_3_2 openA op
    (hol.mono (Set.prod_mono inter_subset_left Subset.rfl)) ⟨j,le_rfl⟩ count
  obtain ⟨t,b,z⟩ := roots x j
  obtain ⟨l,_⟩ := (eq _ i).subset ⟨b,z⟩
  have atRoot (y) (s : y ∈ W) := (eq y s).symm.subset (mem_range_self l)
  refine ⟨W,small.trans inter_subset_left,domain.1,domain.2.nonempty,
    α l,(data l).2.2.2.1,fun _ m => (atRoot _ m).1,?_⟩
  intro y a
  filter_upwards [(domain.1.prod (data l).1).eventually_mem
    (show (y,α l y) ∈ W ×ˢ T l from ⟨a,(data l).2.2.1 a⟩)] with v m
  obtain ⟨_,nz,id⟩ := (data l).2.2.2.2.2 _ m.1 _ m.2
  constructor
  · intro root
    rw [show F (v.1,v.2) = 0 from root] at id
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp id.symm).resolve_left nz))
  intro hit
  rw [hit]
  exact (atRoot _ m.1).2

lemma nearby (poly : WeierstrassPolynomial U d P) (op : IsOpen D)
    {x t} (i : x ∈ U) (m : t ∈ D) (hit : (P x).eval t = 0) :
    ∀ᶠ y in 𝓝 x, ∃ w ∈ D, (P y).eval w = 0 := by
  classical
  let F := fun z : Space k × ℂ => (P z.1).eval z.2
  have fin (y) (j : y ∈ U) : (zerosAt F D y).Finite :=
    (P y).roots.toFinset.finite_toSet.subset fun w l => Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (poly.2.2.1 _ j).1.ne_zero).mpr l.2)
  have region := p179_l03_open poly.1 op (weier_diff poly D) fin 1
  have atX : 1 ≤ (zerosAt F D x).ncard := (ncard_pos (fin _ i)).mpr ⟨t,m,hit⟩
  filter_upwards [region.eventually_mem ⟨i,atX⟩] with y j
  exact (ncard_pos (fin _ j.1)).mp j.2

/-- Refine an open patch once per coordinate. -/
lemma simultaneous {P : Fin m → Space k → Polynomial ℂ} {D : Fin m → Set ℂ}
    {d : Fin m → ℕ} (poly : ∀ i, WeierstrassPolynomial U (d i) (P i))
    (op : ∀ i, IsOpen (D i)) (o : IsOpen V) (ne : V.Nonempty) (sub : V ⊆ U)
    (roots : ∀ i, ∀ x ∈ V, ∃ t ∈ D i, (P i x).eval t = 0) (s : Finset (Fin m)) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ ∀ i ∈ s, Branch (P i) W (D i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨V,Subset.rfl,o,ne,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,j,b,n,prev⟩ := ih
    obtain ⟨W,a,w,y,next⟩ := branch (poly i) (op i) b n (j.trans sub)
      (fun x m => roots i x (j m))
    refine ⟨W,a.trans j,w,y,?_⟩
    intro l m
    rcases Finset.mem_insert.mp m with rfl|h
    · exact next
    obtain ⟨g,d,t,u⟩ := prev l h
    exact ⟨g,d.mono a,t.mono_left a,fun x i => u x (a i)⟩

variable (p : Space n) (L : (Space k × Space (n-k)) ≃L[ℂ] Space n)
    (A : Set (Space k)) (H : Fin (n-k) → Space k → Polynomial ℂ)

def decode (z : Space k × Space (n-k)) := p + L z
def encode (z : Space n) := L.symm (z-p)
def π (z : Space n) := (encode p L z).1
def locus := {z | π p L z ∈ A ∧ ∀ i, (H i (π p L z)).eval ((encode p L z).2 i) = 0}

@[simp] lemma left (z) : decode p L (encode p L z) = z := by simp [decode,encode,add_comm p]
@[simp] lemma right (z) : encode p L (decode p L z) = z := by simp [decode,encode]
lemma df : Differentiable ℂ (encode p L) := by unfold encode;fun_prop
lemma dg : Differentiable ℂ (decode p L) := by unfold decode;fun_prop
lemma dp : Differentiable ℂ (π p L) := (df p L).fst

variable {A H} {deg : Fin (n-k) → ℕ}

lemma analytic (o : IsOpen A) (poly : ∀ i, WeierstrassPolynomial A (deg i) (H i)) :
    Subvariety (π p L ⁻¹' A) (locus p L A H) := by
  refine eqns (o.preimage (dp p L).continuous) (fun _ m => m.1)
    (fun i z => (H i (π p L z)).eval ((encode p L z).2 i)) ?_ (fun _ m => and_iff_right m)
  intro i
  have h := ((dp p L).prodMk ((differentiable_apply i).comp (df p L).snd))
  exact (weier_diff (poly i) univ).comp
    (f := fun z => (π p L z,(encode p L z).2 i))
    h.differentiableOn
    (fun _ m => ⟨m,mem_univ _⟩)

lemma chart {W : Set (Space k)} (o : IsOpen W) (sub : W ⊆ A)
    {β : Space k → Space (n-k)} (d : DifferentiableOn ℂ β W)
    {x : Space k} (m : x ∈ W)
    (unique : ∀ i, ∀ᶠ y in 𝓝 (x,β x i), (H i y.1).eval y.2 = 0 ↔ y.2 = β y.1 i) :
    GraphAt (locus p L A H) (decode p L (x,β x)) k := by
  let q := decode p L (x,β x)
  let F (z) := (π p L z - x,(encode p L z).2 - β (π p L z))
  let G (z : Space k × Space (n-k)) := decode p L (z.1 + x,z.2 + β (z.1 + x))
  have le : k ≤ n := by
    have eq := L.toLinearEquiv.finrank_eq
    simp [Space,p013_l04,Module.finrank_prod] at eq
    omega
  have coord (i : Fin (n-k)) :
      Tendsto (fun z => (π p L z,(encode p L z).2 i)) (𝓝 q) (𝓝 (x,β x i)) := by
    simpa [q,π] using (((dp p L).prodMk
      ((differentiable_apply i).comp (df p L).snd)).continuous.tendsto q)
  refine exercise_6_5_8.mpr ⟨F,G,le,by simp [F,π,Prod.mk_zero_zero],?_,?_⟩
  · have near : ∀ᶠ z in 𝓝 q, π p L z ∈ W :=
      ((dp p L).continuous.tendsto q).eventually
        (o.eventually_mem (by simpa [π,q] using m))
    filter_upwards [near,eventually_all.mpr (fun i => (coord i).eventually (unique i))] with z j h
    have diff := (d.differentiableAt (o.mem_nhds j)).comp z (dp p L z)
    refine ⟨((dp p L z).sub_const _).prodMk (((df p L z).snd).sub diff),?_,?_⟩
    · simp [G,F,π]
    change z ∈ locus p L A H ↔ (encode p L z).2 - β (π p L z) = 0
    rw [sub_eq_zero]
    exact ⟨fun u => funext fun i => (h i).mp (u.2 i),
      fun u => ⟨sub j,fun i => (h i).mpr (congrFun u i)⟩⟩
  have near : ∀ᶠ z : Space k × Space (n-k) in 𝓝 0, z.1 + x ∈ W :=
    (show Continuous (fun z : Space k × Space (n-k) => z.1 + x) by fun_prop).continuousAt.eventually
      (o.eventually_mem (by simpa using m))
  filter_upwards [near] with z i
  have u : DifferentiableAt ℂ (fun z : Space k × Space (n-k) => z.1 + x) z :=
    differentiableAt_fst.add_const _
  exact ⟨(dg p L _).comp _ (u.prodMk
    (differentiableAt_snd.add ((d.differentiableAt (o.mem_nhds i)).comp
      (f := fun z : Space k × Space (n-k) => z.1 + x) z u))),by simp [F,G,π]⟩

/-- Every regular chart of the simultaneous locus contains a graph of
the prepared dimension. No condition is imposed on branch multiplicities. -/
lemma dimension (o : IsOpen A) (poly : ∀ i, WeierstrassPolynomial A (deg i) (H i)) :
    PureDimension (locus p L A H) k := by
  classical
  rintro q ⟨l,g⟩
  let x := π p L q
  let t := (encode p L q).2
  have lim : Tendsto (decode p L) (𝓝 (x,t)) (𝓝 q) := by
    simpa [x,t,π] using (dg p L).continuous.tendsto (encode p L q)
  obtain ⟨r,pos,small⟩ := Metric.mem_nhds_iff.mp (lim.eventually (p185_l17 g))
  have persist (i) := nearby (poly i) isOpen_ball (show x ∈ A from g.1.1)
    (mem_ball_self (x := t i) pos) (g.1.2 i)
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp
    ((o.eventually_mem (show x ∈ A from g.1.1)).and
      ((isOpen_ball.eventually_mem (mem_ball_self (x := x) pos)).and (eventually_all.mpr persist)))
  obtain ⟨W,w,a,ne,branches⟩ := simultaneous poly
    (D := fun i => ball (t i) r) (fun _ => isOpen_ball) isOpen_ball
    ⟨x,mem_ball_self sp⟩ (fun _ j => (sub j).1) (fun i _ j => (sub j).2.2 i) Finset.univ
  choose b d into uniq using fun i => branches i (Finset.mem_univ _)
  let β (z) : Space (n-k) := fun i => b i z
  obtain ⟨z,j⟩ := ne
  have atZ := chart p L (H := H) (A := A) (β := β) a (fun _ h => (sub (w h)).1)
    (differentiableOn_pi.mpr d) j (fun i => uniq i _ j)
  have near : (z,β z) ∈ ball (x,t) r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (sub (w j)).2.1 ((dist_pi_lt_iff pos).mpr (fun i => into i j))
  have eq := exercise_6_5_6 (small near atZ.1) atZ
  exact eq ▸ g

variable {p} {X : Set (Space n)}

lemma localDim (a : EquationsAt p X) (m : p ∈ X) : ∃ k, LocalDimension X p k := by
  let S (i : Fin (n+1)) := {q | GraphAt X q i.val}
  have sub : Reg X ⊆ ⋃ i, S i := by
    rintro q ⟨l,g⟩
    exact mem_iUnion.mpr ⟨⟨l,Nat.lt_succ_of_le (dimension_bound g)⟩,g⟩
  have mem := closure_mono sub (regular_accumulates a m)
  rw [closure_iUnion_of_finite] at mem
  obtain ⟨i,h⟩ := mem_iUnion.mp mem
  have bound : BddAbove {l | p ∈ closure {q | GraphAt X q l}} := by
    refine ⟨n,?_⟩
    intro l j
    obtain ⟨_,g⟩ := closure_nonempty_iff.mp
      (show (closure {q | GraphAt X q l}).Nonempty from ⟨p,j⟩)
    exact dimension_bound g
  obtain ⟨k,hk⟩ := bound.exists_isGreatest_of_nonempty ⟨i.val,h⟩
  exact ⟨k,m,hk⟩

lemma cylinder (a : EquationsAt p X) (dim : LocalDimension X p k) :
    ∃ (L : (Space k × Space (n-k)) ≃L[ℂ] Space n), ∃ s r d P,
      CylinderData X p L s r d P := by
  have le : k ≤ n := by
    obtain ⟨q,g⟩ := closure_nonempty_iff.mp
      (show (closure {q | GraphAt X q k}).Nonempty from ⟨p,dim.2.1⟩)
    exact dimension_bound g
  let T := Equiv.addLeft p
  have c : T 0 = p := add_zero _
  have d : Differentiable ℂ T := by change Differentiable ℂ (fun z => p+z);fun_prop
  have e : Differentiable ℂ T.symm := by change Differentiable ℂ (fun z => -p+z);fun_prop
  have data : EquationsAt 0 (T ⁻¹' X) := SimultaneousPreparation.pull (by rwa [c]) d
  have bound : VerticalPlane.BoundedBy (T ⁻¹' X) k := by
    have each (i : Fin (n+1)) : ∀ᶠ z in 𝓝 p, GraphAt X z i.val → i.val ≤ k := by
      by_cases lt : i.val ≤ k
      · exact .of_forall fun _ _ => lt
      have h : p ∉ closure {z | GraphAt X z i.val} := fun j => lt (dim.2.2 j)
      exact (isClosed_closure.isOpen_compl.eventually_mem h).mono fun _ b w =>
        (b (subset_closure w)).elim
    have lim : Tendsto T (𝓝 0) (𝓝 p) := c ▸ d.continuous.tendsto 0
    filter_upwards [lim.eventually (eventually_all.mpr each)] with z j
    intro l g
    have orig : GraphAt X (T z) l :=
      SingularDimension.transport (.of_forall fun x => ⟨d x,T.symm_apply_apply x⟩)
        (.of_forall fun x => ⟨e x,T.apply_symm_apply x⟩) g
    exact j ⟨l,Nat.lt_succ_of_le (dimension_bound orig)⟩ orig
  obtain ⟨L,iso⟩ := VerticalPlane.choose data (show T 0 ∈ X by rw [c];exact dim.1) le bound
  have prep : EquationsAt 0 {z | p + L z ∈ X} := SimultaneousPreparation.pull
    (f := fun z => p + L z) (by simpa using a) (by fun_prop)
  obtain ⟨s,r,b,P,h,_⟩ := commonBox L dim.2.1 prep dim.1 iso
    (Q := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨L,s,r,b,P,h⟩

end PureEnvelope

open PureEnvelope

/-- Supporting the omitted implication on p.194. Simultaneous preparation
places any analytic germ in a pure one of exactly its local dimension.
The additional tuples of independently chosen roots need not be in X. -/
lemma pureEnvelopeOfGerm {n : ℕ} {X : Set (Space n)} {p : Space n}
    (a : EquationsAt p X) (m : p ∈ X) :
    ∃ k Z, LocalDimension X p k ∧ PureGerm p Z k ∧ (∀ᶠ z in 𝓝 p, z ∈ X → z ∈ Z) := by
  obtain ⟨k,dim⟩ := localDim a m
  obtain ⟨L,s,r,d,P,h⟩ := cylinder a dim
  have poly := fun i => (h.prepared i).2
  have origin : encode p L p ∈ ball (0:Space k) s ×ˢ ball (0:Space (n-k)) r := by
    simp [encode,h.basePositive,h.fiberPositive]
  refine ⟨k,locus p L (ball 0 s) P,dim,⟨_,_,origin.1,analytic p L isOpen_ball poly,
    EventuallyEq.rfl,dimension p L isOpen_ball poly⟩,?_⟩
  filter_upwards [((df p L).continuous.tendsto p).eventually
    ((isOpen_ball.prod isOpen_ball).eventually_mem origin)] with z j
  intro hit
  exact ⟨j.1,h.equations _ j.1 _ j.2
    (show decode p L (encode p L z) ∈ X by rwa [left])⟩

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
