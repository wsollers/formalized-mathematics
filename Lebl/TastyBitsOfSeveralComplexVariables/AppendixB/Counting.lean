import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Residues

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Metric Filter Complex Function
open scoped Topology Classical
variable {U P : Set ℂ} {f g : ℂ → ℂ} {a : ℂ} {A : Contour}

def Inside (A : Contour) := {z | z ∉ A.K ∧ A.index z ≠ 0}

structure Admissible (A : Contour) (U : Set ℂ) : Prop where
  openSet : IsOpen U
  trace : A.K ⊆ U
  outside : ∀ z ∉ U, A.index z = 0
  binary : ∀ z ∉ A.K, A.index z = 0 ∨ A.index z = 1

lemma inside_sub (b : Admissible A U) : Inside A ⊆ U :=
  fun z hz => by_contra fun m => hz.2 (b.outside z m)

lemma fill_compact (A : Contour) : IsCompact (A.K ∪ Inside A) := by
  obtain ⟨r,h⟩ := A.compact.isBounded.subset_ball 0
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isOpen_compl_iff.mp
    (isOpen_iff_mem_nhds.mpr fun z hz => ?_),isBounded_ball.subset
      (union_subset h fun w hw => by_contra fun t => hw.2 (A.index_ball h t))⟩
  have e : z ∉ A.K := fun q => hz (.inl q)
  have v : A.index z = 0 := by_contra fun t => hz (.inr ⟨e,t⟩)
  filter_upwards [A.compact.isClosed.isOpen_compl.eventually_mem e,A.index_near e] with w hw l
  exact fun m => m.elim hw (fun u => u.2 (l.trans v))

def Good (U P : Set ℂ) (f : ℂ → ℂ) := {z | z ∈ U \ P ∧ f z ≠ 0}

-- A whole zero component cannot be enclosed without meeting the trace.
private lemma isolated_bad (b : Admissible A U) (h : SphereMeromorphic U P f)
    (q : A.K ⊆ Good U P f) (x) (hx : x ∈ A.K ∪ Inside A) :
    ∀ᶠ w in 𝓝[≠] x, w ∈ Good U P f := by
  obtain ⟨_,_,_,o,d,l⟩ := h
  have split (y) (hy : y ∈ A.K ∪ Inside A) :
      (∀ᶠ z in 𝓝 y, f z = 0) ∨ (∀ᶠ z in 𝓝[≠] y, z ∈ Good U P f) := by
    by_cases p : y ∈ P
    · exact .inr ((l y p).2.and ((l y p).1.eventually (Bornology.eventually_ne_cobounded 0)))
    have m : y ∈ U \ P := ⟨union_subset b.trace (inside_sub b) hy,p⟩
    exact ((d.analyticOnNhd o _ m).eventually_eq_zero_or_eventually_ne_zero).imp_right
      fun t => ((o.eventually_mem m).filter_mono nhdsWithin_le_nhds).and t
  apply (split x hx).resolve_left
  intro z
  let E := {y | y ∈ A.K ∪ Inside A ∧ ∀ᶠ w in 𝓝 y, f w = 0}
  have C : IsClosed E := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    have t := isClosed_iff_frequently.mp (fill_compact A).isClosed y (hy.mono fun _ v => v.1)
    refine ⟨t,(split y t).resolve_right fun w => hy ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp w] with a ha
    intro e
    by_cases r : a = y
    · subst a
      obtain ⟨u,m,n⟩ := (w.and (e.2.filter_mono nhdsWithin_le_nhds)).exists
      exact m.2 n
    exact (ha r).2 e.2.self_of_nhds
  have O : IsOpen E := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have ne : y ∉ A.K := fun i => (q i).2 hy.2.self_of_nhds
    have v : y ∈ Inside A := hy.1.resolve_left ne
    filter_upwards [A.compact.isClosed.isOpen_compl.eventually_mem ne,A.index_near ne,
      eventually_eventually_nhds.mpr hy.2] with u m e t
    exact ⟨.inr ⟨m,fun r => v.2 (e.symm.trans r)⟩,t⟩
  have all := IsClopen.eq_univ ⟨C,O⟩ ⟨x,hx,z⟩
  obtain ⟨R,H⟩ := (fill_compact A).isBounded.subset_ball 0
  have t : (R:ℂ) ∈ E := all.symm ▸ mem_univ _
  have u := mem_ball_zero_iff.mp (H t.1)
  rw [Complex.norm_real,Real.norm_eq_abs] at u
  exact u.not_ge (le_abs_self _)

def Counts (A : Contour) (P : Set ℂ) (f : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ) :=
  (∀ z, z ∈ S ↔ z ∈ Inside A ∧ (z ∈ P ∨ f z = 0)) ∧
  ∀ z ∈ S, 0 < m z ∧ (z ∈ P → PoleOrder f z (m z)) ∧
    (z ∉ P → analyticOrderAt f z = m z)

def weightedCount (P : Set ℂ) (S : Finset ℂ) (m : ℂ → ℕ) (g : ℂ → ℂ) :=
  ∑ z ∈ S, (if z ∈ P then -(m z : ℂ) else (m z : ℂ)) * g z

theorem theorem_B_25_weighted (b : Admissible A U) (h : SphereMeromorphic U P f)
    (q : A.K ⊆ Good U P f) (d : DifferentiableOn ℂ g U) :
    ∃ S m, Counts A P f S m ∧ period⁻¹ * A.J (weighted f g) = weightedCount P S m g := by
  have o := h.2.2.2.1
  have D := h.2.2.2.2.1
  have B := h.2.2.2.2.2
  let G := Good U P f
  have op : IsOpen G := D.continuousOn.isOpen_inter_preimage o isOpen_compl_singleton
  let T := (A.K ∪ Inside A) \ G
  have fin : T.Finite := by
    by_contra l
    obtain ⟨x,hx,t⟩ := Set.Infinite.exists_accPt_of_subset_isCompact l (fill_compact A) sdiff_subset
    exact (accPt_iff_frequently_nhdsNE.mp t) ((isolated_bad b h q x hx).mono
      fun _ w v => v.2 w)
  let S := fin.toFinset
  have E (z) : z ∈ S ↔ z ∈ Inside A ∧ (z ∈ P ∨ f z = 0) := by
    rw [show S = fin.toFinset from rfl,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨i,n⟩
      have t : z ∈ Inside A := i.resolve_left fun l => n (q l)
      exact ⟨t,or_iff_not_imp_left.mpr fun m => by_contra fun v => n ⟨⟨inside_sub b t,m⟩,v⟩⟩
    rintro ⟨i,n⟩
    exact ⟨.inr i,fun m => n.elim m.1.2 m.2⟩
  have factor (z) (hz : z ∈ S) : ∃ k : ℕ, 0 < k ∧ (z ∈ P → PoleOrder f z k) ∧
      (z ∉ P → analyticOrderAt f z = k) ∧
      Residue (weighted f g) z = (if z ∈ P then -(k:ℂ) else (k:ℂ)) * g z := by
    obtain ⟨i,n⟩ := (E z).mp hz
    have t := d.analyticOnNhd b.openSet z (inside_sub b i)
    by_cases p : z ∈ P
    · obtain ⟨k,l,u,c,e,r⟩ := order_of_pole
        ((B z p).2.mono fun _ hw => D.differentiableAt (o.mem_nhds hw)) (B z p).1
      refine ⟨k,l,fun _ => ⟨l,u,c,e,r⟩,fun v => (v p).elim,?_⟩
      rw [if_pos p,← Int.cast_natCast,← Int.cast_neg]
      apply p212_l34 _ c e _ t
      filter_upwards [r,self_mem_nhdsWithin] with w hw ne
      rw [zpow_neg,zpow_natCast,← hw,inv_mul_cancel_left₀ (pow_ne_zero k (sub_ne_zero.mpr ne))]
    have v := D.analyticOnNhd o z ⟨inside_sub b i,p⟩
    have nz := isolated_bad b h q z (.inr i)
    obtain ⟨k,u,c,e,r⟩ := v.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
      intro w
      obtain ⟨_,y,l⟩ := (nz.and (w.filter_mono nhdsWithin_le_nhds)).exists
      exact y.2 l)
    refine ⟨k,Nat.pos_of_ne_zero ?_,fun m => (p m).elim,
      fun _ => v.analyticOrderAt_eq_natCast.mpr ⟨u,c,e,r⟩,?_⟩
    · rintro rfl
      exact e (by simpa [n.resolve_left p] using r.self_of_nhds.symm)
    rw [if_neg p,← Int.cast_natCast]
    apply p212_l34 _ c e _ t
    simpa [smul_eq_mul] using r.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
  choose! m pos poles zeros res using factor
  have out (z) (hz : z ∉ G ∪ ↑S) : A.index z = 0 := by
    by_contra l
    have k : z ∉ G := fun v => hz (.inl v)
    exact hz (.inr (fin.mem_toFinset.mpr ⟨.inr ⟨fun v => k (q v),l⟩,k⟩))
  have sub : (↑S : Set ℂ) ⊆ (G ∪ ↑S) \ A.K := fun _ l => ⟨.inr l,((E _).mp l).1.1⟩
  have O : IsOpen (G ∪ ↑S) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hx with u|u
    · exact mem_of_superset (op.mem_nhds u) subset_union_left
    filter_upwards [eventually_nhdsWithin_iff.mp (isolated_bad b h q x (.inr ((E _).mp u).1))]
      with y hy
    by_cases l : y = x
    · exact .inr (l.symm ▸ u)
    exact .inl (hy l)
  have w : DifferentiableOn ℂ (weighted f g) G :=
    (d.mono fun _ m => m.1.1).mul (((D.deriv o).mono (fun _ m => m.1)).div
      (D.mono fun _ m => m.1) (fun _ m => m.2))
  have L := theorem_B_24 A O (q.trans subset_union_left) out S sub (w.mono
    (fun _ u => u.1.resolve_right u.2))
  refine ⟨S,m,⟨E,fun z hz => ⟨pos z hz,poles z hz,zeros z hz⟩⟩,?_⟩
  rw [L,inv_mul_cancel_left₀ period_ne]
  refine Finset.sum_congr rfl fun z hz => ?_
  have i := ((E z).mp hz).1
  rw [(b.binary z i.1).resolve_left i.2,one_mul,res z hz]
abbrev WeightedArgumentPrinciple := @theorem_B_25_weighted

theorem theorem_B_25 (b : Admissible A U) (h : SphereMeromorphic U P f)
    (q : A.K ⊆ Good U P f) :
    ∃ S m, Counts A P f S m ∧ period⁻¹ * A.J (fun w => deriv f w / f w) =
      (∑ z ∈ S, if z ∈ P then 0 else (m z:ℂ)) - ∑ z ∈ S, if z ∈ P then (m z:ℂ) else 0 := by
  obtain ⟨S,m,t,e⟩ := theorem_B_25_weighted b h q (differentiableOn_const (c := (1:ℂ)))
  refine ⟨S,m,t,?_⟩
  unfold weighted at e
  simp only [one_mul,weightedCount,mul_one] at e
  rw [e,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by split <;> simp
abbrev ArgumentPrinciple := @theorem_B_25

theorem p212_l31 (P : RegularPath) (h : PositiveJordanPath P) (o : IsOpen U)
    (s : ∀ z, InBoundedComponent P z → z ∈ U) (t : Trace P ⊆ U) :
    Admissible (loop P h.1) U := ⟨o,t,(p211_l51 P h s t).1,(p211_l51 P h s t).2.1⟩
abbrev AdmissibleJordanPath := @p212_l31

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
