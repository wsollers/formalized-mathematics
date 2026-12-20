import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalZeros
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Parameters
import Mathlib.Data.Set.Card

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Metric Set Polynomial Function
open scoped Topology
variable {n m : ℕ} {U : Set (Space n)} {D : Set ℂ}
  {F : Space n × ℂ → ℂ} {p : Space n}

abbrev zerosAt (F : Space n × ℂ → ℂ) (D : Set ℂ) (x : Space n) :=
  p176_l46 D (fun t => F (x,t))

private lemma translated_coeff {P : Space n → ℂ[X]} {k : ℕ}
    (h : definition_6_2_2 U k P) {x : Space n} (u : x ∈ U) (b : ℂ) (i : ℕ) :
    DifferentiableAt ℂ (fun y => ((P y).comp (X - C b)).coeff i) x := by
  have d (j) (m : j ∈ Finset.range (k+1)) :
      DifferentiableAt ℂ (fun y => (P y).coeff j * ((X-C b)^j).coeff i) x := by
    refine DifferentiableAt.mul_const ?_ _
    rcases (Nat.le_of_lt_succ (Finset.mem_range.mp m)).eq_or_lt with rfl|l
    · refine (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [h.1.mem_nhds u] with y hy
      obtain ⟨mon,e⟩ := h.2.2.1 _ hy
      rw [← e,coeff_natDegree,mon.leadingCoeff]
    exact (h.2.2.2.2 j l).differentiableAt (h.1.mem_nhds u)
  refine (DifferentiableAt.fun_sum (u := Finset.range (k+1)) d).congr_of_eventuallyEq ?_
  filter_upwards [h.1.mem_nhds u] with y hy
  rw [comp_eq_sum_left,sum_over_range (P y) (f := fun j a => C a * (X-C b)^j)
    (by simp),finsetSum_coeff,(h.2.2.1 _ hy).2]
  simp only [coeff_C_mul]

-- A tube may be chosen inside any prescribed neighborhood of this root.
-- The exponent does not depend on the parameter, even at a multiple zero.
lemma root_tube (o : IsOpen U) (d : IsOpen D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (a : p ∈ U) (fin : (zerosAt F D p).Finite) {b : ℂ} (m : b ∈ zerosAt F D p)
    {W : Set ℂ} (w : W ∈ 𝓝 b) :
    ∃ (T : Set ℂ) (k : ℕ) (v : Space n × ℂ → ℂ), IsOpen T ∧ b ∈ T ∧
      T ⊆ W ∩ D ∧ 0 < k ∧
      (∃ Q : Space n → ℂ[X], ∀ᶠ x in 𝓝 p, (Q x).Monic ∧ (Q x).natDegree = k ∧
        (∀ i, DifferentiableAt ℂ (fun y => (Q y).coeff i) x) ∧
        (∀ z, z ∈ (Q x).roots ↔ z ∈ T ∧ F (x,z) = 0) ∧
        ∀ z ∈ T, analyticOrderAt (fun w => F (x,w)) z = ((Q x).rootMultiplicity z : ℕ∞)) ∧
      ∀ᶠ x in 𝓝 p, (∃ z ∈ T, F (x,z) = 0) ∧
        ∀ y ∈ T, (∀ z ∈ T, F (x,z) = 0 → z = y) → ∀ z ∈ T,
          DifferentiableAt ℂ v (x,z) ∧ v (x,z) ≠ 0 ∧ F (x,z) = v (x,z) * (z-y)^k := by
  let L (t : Space n × ℂ) := (p+t.1,b+t.2)
  let R (t : Space n × ℂ) := (t.1-p,t.2-b)
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have dr : Differentiable ℂ R := by unfold R; fun_prop
  have c : Tendsto L (𝓝 0) (𝓝 (p,b)) := by simpa [L] using dl.continuous.tendsto 0
  have f : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ (F ∘ L) t :=
    (c.eventually ((o.prod d).eventually_mem ⟨a,m.1⟩)).mono fun _ i =>
      (h.differentiableAt ((o.prod d).mem_nhds i)).comp _ (dl _)
  have t : Tendsto (fun z : ℂ => ((0:Space n),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have an : AnalyticAt ℂ (fun z => F (L (0,z))) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((t.eventually f).mono fun _ i => i.comp _ (by fun_prop))
  have lim : Tendsto (fun z : ℂ => b+z) (𝓝 0) (𝓝 b) := by
    simpa using! (continuous_const.add continuous_id : Continuous (fun z : ℂ => b+z)).tendsto 0
  have ne : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (L (0,z)) = 0 := by
    intro e
    have u := (fin.sdiff (t := {b})).isClosed.isOpen_compl.eventually_mem
      (show b ∈ (zerosAt F D p \ {b})ᶜ by simp)
    obtain ⟨z,l,q,i,j⟩ := (eventually_mem_nhdsWithin.and
      ((e.and (lim.eventually ((d.eventually_mem m.1).and u))).filter_mono
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact j ⟨⟨i,by simpa [L] using q⟩,by simpa using (show z ≠ 0 from l)⟩
  obtain ⟨k,g,dg,ng,eq⟩ := an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  have pos : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact ng (by simpa [L,show F (p,b) = 0 from m.2,eq_comm] using eq.self_of_nhds))
  obtain ⟨s,r,P,u,sp,rp,wp,_,du,e⟩ := theorem_6_2_3 f
    (an.analyticOrderAt_eq_natCast.mpr ⟨g,dg,ng,eq⟩)
  obtain ⟨ρ,y,j⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.eventually_mem (mem_ball_self (x := (0:ℂ)) rp)).and
      (lim.eventually (inter_mem w (d.mem_nhds m.1))))
  let T := {z : ℂ | z-b ∈ ball 0 ρ}
  have back (z : ℂ) : b + (z-b) = z := by abel
  have into (z) (l : z ∈ T) : z ∈ W ∩ D := by simpa only [back] using! (j l).2
  have op : IsOpen T := isOpen_ball.preimage (continuous_id.sub (continuous_const (y := b)))
  let Q := fun x => (P (x-p)).comp (X-C b)
  have l : Tendsto (fun x => x-p) (𝓝 p) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := p))).tendsto p
  refine ⟨T,k,u ∘ R,op,by simp [T,y],fun z => into z,pos,⟨Q,?_⟩,?_⟩
  all_goals
    filter_upwards [l (ball_mem_nhds _ sp),l.eventually (p170_l18 wp y)]
      with x hx roots
    have v (z) (m : z ∈ T) : R (x,z) ∈ ball 0 s ×ˢ ball 0 r := ⟨hx,(j m).1⟩
    have fac (z) (m : z ∈ T) : F (x,z) = u (R (x,z)) * (P (x-p)).eval (z-b) := by
      simpa only [comp_apply,L,R,back,show p+(x-p) = x by abel] using (e _ (v z m)).2
    obtain ⟨mon,deg⟩ := wp.2.2.1 _ hx
  · have monic : (Q x).Monic := mon.comp_X_sub_C b
    have ev (z) : (Q x).eval z = (P (x-p)).eval (z-b) := by simp [Q,eval_comp]
    refine ⟨monic,by simp [Q,natDegree_comp,deg],fun i =>
      (translated_coeff wp hx b i).comp x (differentiableAt_id.sub_const p),?_,?_⟩
    · intro z
      rw [mem_roots monic.ne_zero,IsRoot.def,ev]
      exact ⟨fun a => by
        have tz : z ∈ T := roots _ ((mem_roots mon.ne_zero).mpr a)
        exact ⟨tz,by rw [fac _ tz,a,mul_zero]⟩,
        fun ⟨tz,w⟩ => (mul_eq_zero.mp ((fac _ tz).symm.trans w)).resolve_left (e _ (v z tz)).1⟩
    intro z tz
    let A (w : ℂ) := u (R (x,w))
    have da : DifferentiableOn ℂ A T := du.comp
      (show DifferentiableOn ℂ (fun w : ℂ => R (x,w)) T from
        (dr.comp (by fun_prop : Differentiable ℂ (fun w : ℂ => (x,w)))).differentiableOn) v
    have eq : (fun w => F (x,w)) =ᶠ[𝓝 z] A * (fun w => (Q x).eval w) :=
      (op.eventually_mem tz).mono fun w m => by rw [Pi.mul_apply,ev]; exact fac _ m
    rw [analyticOrderAt_congr eq,analyticOrderAt_mul (da.analyticAt (op.mem_nhds tz))
      ((Q x).differentiable.analyticAt z),show analyticOrderAt A z = 0 from analyticOrderAt_eq_zero.mpr (.inr (e _ (v z tz)).1),
      zero_add,p171_l30 _ monic.ne_zero]
  have root (z) (a : z ∈ (P (x-p)).roots) : b+z ∈ T ∧ F (x,b+z) = 0 := by
    have l : b+z ∈ T := by simpa [T] using roots z a
    exact ⟨l,by rw [fac _ l,add_sub_cancel_left,show (P (x-p)).eval z = 0 from
      isRoot_of_mem_roots a,mul_zero]⟩
  constructor
  · obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (P (x-p)) (by
      rw [degree_eq_natDegree mon.ne_zero,deg]; exact_mod_cast pos.ne')
    exact ⟨_,root _ ((mem_roots mon.ne_zero).mpr hz)⟩
  intro y _ unique z m
  have same (t) (i : t ∈ (P (x-p)).roots) : t = y-b := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact unique _ (root _ i).1 (root _ i).2
  refine ⟨(du.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds (v z m))).comp _ (dr _),
    (e _ (v z m)).1,?_⟩
  rw [fac _ m,(p177_l12 _ mon deg pos.ne' _ same).1,eval_pow,eval_sub,eval_X,eval_C,
    show z-b-(y-b) = z-y by abel]
  rfl

theorem p179_l03_open (o : IsOpen U) (d : IsOpen D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (finite : ∀ x ∈ U, (p176_l46 D (fun t => F (x,t))).Finite) (m : ℕ) :
    IsOpen {x ∈ U | m ≤ (p176_l46 D (fun t => F (x,t))).ncard} := by
  classical
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨a,l⟩
  let Z := zerosAt F D p
  have f : Z.Finite := finite p a
  letI := f.fintype
  obtain ⟨W,w,s⟩ := f.t2_separation
  have persist (i : Z) : ∀ᶠ x in 𝓝 p, ∃ z ∈ W i, z ∈ zerosAt F D x := by
    obtain ⟨T,k,v,_,_,sub,_,_,ev⟩ := root_tube o d h a f i.property ((w i).2.mem_nhds (w i).1)
    filter_upwards [ev] with x hx
    obtain ⟨z,t,e⟩ := hx.1
    exact ⟨z,(sub t).1,(sub t).2,e⟩
  filter_upwards [o.mem_nhds a,eventually_all.mpr persist] with x hx j
  choose z t e using j
  have inj : Injective z := by
    intro i k eq
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (s i.property k.property ne) (t i) (eq.symm ▸ t k)
  have c := ncard_le_ncard (show range z ⊆ zerosAt F D x from
    range_subset_iff.mpr e) (finite x hx)
  rw [ncard_range_of_injective inj,Nat.card_eq_fintype_card,fintypeCard_eq_ncard] at c
  exact ⟨hx,l.trans c⟩
abbrev LowerSemicontinuousGeometricCount := @p179_l03_open

theorem exercise_6_3_2 (o : IsOpen U) (d : IsOpen D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (a : p ∈ U) (count : ∀ x ∈ U, (p176_l46 D (fun t => F (x,t))).Finite ∧
      (p176_l46 D (fun t => F (x,t))).ncard = m) :
    ∃ (V : Set (Space n)) (T : Fin m → Set ℂ) (α : Fin m → Space n → ℂ)
      (k : Fin m → ℕ) (v : Fin m → Space n × ℂ → ℂ),
      Chapter00.Domain V ∧ p ∈ V ∧ V ⊆ U ∧ Pairwise (Disjoint on T) ∧
      (∀ x ∈ V, p176_l46 D (fun t => F (x,t)) = range (fun i => α i x)) ∧
      ∀ i, IsOpen (T i) ∧ T i ⊆ D ∧ MapsTo (α i) V (T i) ∧ DifferentiableOn ℂ (α i) V ∧
        0 < k i ∧ ∀ x ∈ V, ∀ z ∈ T i, DifferentiableAt ℂ (v i) (x,z) ∧
          v i (x,z) ≠ 0 ∧ F (x,z) = v i (x,z) * (z-α i x)^k i := by
  classical
  let Z := zerosAt F D p
  have f : Z.Finite := (count p a).1
  letI := f.fintype
  let b : Fin m ≃ Z := (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard Z).trans
    (count p a).2)).symm
  obtain ⟨W,w,s⟩ := f.t2_separation
  choose T k v op center sub pos _poly ev using fun i => root_tube o d h a f (b i).property
    ((w (b i)).2.mem_nhds (w (b i)).1)
  have dis : Pairwise (Disjoint on T) := fun i j ij =>
    (s (b i).property (b j).property (fun e => ij (b.injective (Subtype.ext e)))).mono
      ((sub i).trans inter_subset_left) ((sub j).trans inter_subset_left)
  obtain ⟨r,rp,t⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem a).and (eventually_all.mpr ev))
  let V := ball p r
  have inc : V ⊆ U := fun _ i => (t i).1
  have sel (i : Fin m) (x : Space n) : ∃ z, x ∈ V → z ∈ T i ∧ F (x,z) = 0 := by
    by_cases l : x ∈ V
    · obtain ⟨z,u⟩ := ((t l).2 i).1
      exact ⟨z,fun _ => u⟩
    exact ⟨0,fun y => (l y).elim⟩
  choose α g using sel
  have full (x) (hx : x ∈ V) : p176_l46 D (fun z => F (x,z)) = range (fun i => α i x) := by
    have inj : Injective (fun i => α i x) := by
      intro i j e
      by_contra ne
      exact disjoint_left.mp (dis ne) (g i x hx).1 (by rw [show α i x = α j x from e]; exact (g j x hx).1)
    refine (eq_of_subset_of_ncard_le ?_ ?_ (count x (inc hx)).1).symm
    · rintro _ ⟨i,rfl⟩
      exact ⟨(sub i (g i x hx).1).2,(g i x hx).2⟩
    · rw [ncard_range_of_injective inj,(count x (inc hx)).2,Nat.card_eq_fintype_card,Fintype.card_fin]
  refine ⟨V,T,α,k,v,⟨isOpen_ball,isConnected_ball rp⟩,mem_ball_self rp,inc,dis,full,?_⟩
  intro i
  have unique (x) (hx : x ∈ V) (z) (l : z ∈ T i) (e : F (x,z) = 0) : z = α i x := by
    obtain ⟨j,rfl⟩ := (full x hx).subset (show z ∈ p176_l46 D (fun t => F (x,t)) from
      ⟨(sub i l).2,e⟩)
    have eq : i = j := Classical.byContradiction fun ne => disjoint_left.mp (dis ne) l (g j x hx).1
    rw [eq]
  have u : MapsTo (α i) V (T i) := fun _ l => (g i _ l).1
  refine ⟨op i,(sub i).trans inter_subset_right,u,?_,pos i,fun x l =>
    ((t l).2 i).2 _ (u l) (unique x l)⟩
  exact proposition_6_3_1 isOpen_ball (op i)
    (h.mono (Set.prod_mono inc ((sub i).trans inter_subset_right))) u fun x l z j =>
      ⟨unique x l z j,fun e => e.symm ▸ (g i x l).2⟩
abbrev DisjointHolomorphicRootTubes := @exercise_6_3_2

theorem proposition_6_3_2 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (h : DifferentiableOn ℂ F (U ×ˢ D)) (a : p ∈ U)
    (count : ∀ x ∈ U, (p176_l46 D (fun t => F (x,t))).Finite ∧
      (p176_l46 D (fun t => F (x,t))).ncard = m) :
    ∃ (V : Set (Space n)) (α : Fin m → Space n → ℂ) (k : Fin m → ℕ)
      (u : Space n × ℂ → ℂ), Chapter00.Domain V ∧ p ∈ V ∧ V ⊆ U ∧
      (∀ i, MapsTo (α i) V D ∧ DifferentiableOn ℂ (α i) V ∧ 0 < k i) ∧
      (∀ x ∈ V, Injective (fun i => α i x)) ∧ DifferentiableOn ℂ u (V ×ˢ D) ∧
      ∀ y ∈ V ×ˢ D, u y ≠ 0 ∧ F y = u y * ∏ i, (y.2-α i y.1)^k i := by
  classical
  obtain ⟨V,T,α,k,v,b,q,l,dis,full,g⟩ := exercise_6_3_2 o.1 d.1 h a count
  have inside (i) := (g i).2.2.1
  let P (s : Finset (Fin m)) (y : Space n × ℂ) := ∏ i ∈ s, (y.2-α i y.1)^k i
  have dp (s) (y : Space n × ℂ) (hy : y.1 ∈ V) : DifferentiableAt ℂ (P s) y := by
    induction s using Finset.induction_on with
    | empty => simp [P,differentiableAt_const]
    | @insert i s e ih =>
      rw [show P (insert i s) = (fun t => (t.2-α i t.1)^k i) * P s by
        funext t; simp [P,e]]
      exact ((differentiableAt_snd.sub (((g i).2.2.2.1.differentiableAt
        (b.1.mem_nhds hy)).comp _ differentiableAt_fst)).pow _).mul ih
  let A (i : Fin m) := Finset.univ.erase i
  let u (y : Space n × ℂ) := if e : ∃ i, y.2 ∈ T i then v e.choose y / P (A e.choose) y
    else F y / P Finset.univ y
  have onTube (i) (y : Space n × ℂ) (t : y.2 ∈ T i) : u y = v i y / P (A i) y := by
    have e : ∃ i, y.2 ∈ T i := ⟨i,t⟩
    have eq : e.choose = i := Classical.byContradiction fun ne => disjoint_left.mp (dis ne) e.choose_spec t
    unfold u
    rw [dif_pos e,eq]
  have result (y : Space n × ℂ) (m : y ∈ V ×ˢ D) :
      DifferentiableAt ℂ u y ∧ u y ≠ 0 ∧ F y = u y * P Finset.univ y := by
    have fac (i) : P Finset.univ y = (y.2-α i y.1)^k i * P (A i) y :=
      (Finset.mul_prod_erase _ (fun i => (y.2-α i y.1)^k i) (Finset.mem_univ i)).symm
    by_cases z : F y = 0
    · obtain ⟨i,e⟩ := (full y.1 m.1).subset
        (show y.2 ∈ p176_l46 D (fun t => F (y.1,t)) from ⟨m.2,z⟩)
      have t : y.2 ∈ T i := e ▸ inside i m.1
      have nz : P (A i) y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j l =>
        pow_ne_zero _ (sub_ne_zero.mpr fun r => disjoint_left.mp
          (dis (Finset.mem_erase.mp l).1) (inside j m.1) (r ▸ t))
      obtain ⟨dv,nv,e⟩ := (g i).2.2.2.2.2 y.1 m.1 y.2 t
      refine ⟨(dv.mul ((dp _ _ m.1).inv nz)).congr_of_eventuallyEq ?_,?_,?_⟩
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds ((g i).1.mem_nhds t)]
          with x hx using (onTube i x hx).trans (div_eq_mul_inv _ _)
      · rw [onTube i y t]; exact div_ne_zero nv nz
      · rw [onTube i y t,fac i,mul_comm _ (P _ y),← mul_assoc,div_mul_cancel₀ _ nz]
        exact e
    have nz : P Finset.univ y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (sub_ne_zero.mpr fun e => z (show y.2 ∈ p176_l46 D (fun t => F (y.1,t))
        from (full _ m.1).symm.subset ⟨i,e.symm⟩).2)
    have df := h.differentiableAt ((o.1.prod d.1).mem_nhds ⟨l m.1,m.2⟩)
    have eq : u =ᶠ[𝓝 y] F / P Finset.univ := by
      filter_upwards [(b.1.prod d.1).mem_nhds m,(dp Finset.univ y m.1).continuousAt.eventually_ne nz]
        with x hx j
      change u x = F x / P Finset.univ x
      by_cases t : ∃ i, x.2 ∈ T i
      · obtain ⟨i,t⟩ := t
        have e := ((g i).2.2.2.2.2 _ hx.1 _ t).2.2
        have r : P Finset.univ x = (x.2-α i x.1)^k i * P (A i) x :=
          (Finset.mul_prod_erase _ (fun i => (x.2-α i x.1)^k i) (Finset.mem_univ i)).symm
        rw [r] at j
        rw [onTube i x t,r,show F x = _ from e]
        field_simp [(mul_ne_zero_iff.mp j).1,(mul_ne_zero_iff.mp j).2]
      · exact dif_neg t
    exact ⟨(df.mul ((dp _ _ m.1).inv nz)).congr_of_eventuallyEq (eq.trans (Eventually.of_forall fun x => div_eq_mul_inv _ _)),by
      rw [eq.self_of_nhds]; exact div_ne_zero z nz,by
      rw [eq.self_of_nhds,Pi.div_apply,div_mul_cancel₀ _ nz]⟩
  refine ⟨V,α,k,u,b,q,l,fun i => ⟨fun _ t => (g i).2.1 (inside i t),
    (g i).2.2.2.1,(g i).2.2.2.2.1⟩,?_,fun y t => (result y t).1.differentiableWithinAt,
    fun y t => (result y t).2⟩
  intro x h i j e
  by_contra ne
  exact disjoint_left.mp (dis ne) (inside i h) (by rw [show α i x = α j x from e]; exact inside j h)
abbrev LocalHolomorphicFactorization := @proposition_6_3_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
