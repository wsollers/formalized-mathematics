import Lebl.BasicAnalysis1.Chapter04.Signs

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

variable {I : Set ℝ} {f F g G : ℝ → ℝ} {a b c x y z L : ℝ}

def Between (c x z : ℝ) := z ∈ Ioo c x ∨ z ∈ Ioo x c

theorem Between.ne (h : Between c x z) : z ≠ c := h.elim (fun u => u.1.ne') (fun u => u.2.ne)

theorem Between.closer (h : Between c x z) : |z-c| < |x-c| := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · rw [abs_of_pos (sub_pos.mpr l), abs_of_pos (sub_pos.mpr (l.trans r))]
    linarith
  · rw [abs_of_neg (sub_neg.mpr r), abs_of_neg (sub_neg.mpr (l.trans r))]
    linarith

theorem Between.inside (h : Between c x z) (hi : I.OrdConnected) (hc : c ∈ I) (hx : x ∈ I) :
    z ∈ I := h.elim (fun u => hi.out hc hx (Ioo_subset_Icc_self u))
      (fun u => hi.out hx hc (Ioo_subset_Icc_self u))

theorem secantPoint (hi : I.OrdConnected) (cf : ContinuousOn f I)
    (df : ∀ z ∈ I \ {c}, HasDerivAt f (F z) z) (hc : c ∈ I) (hx : x ∈ I \ {c}) :
    ∃ z ∈ I \ {c}, Between c x z ∧ F z = slope f c x := by
  rcases (show x ≠ c from hx.2).lt_or_gt with t|t
  · have s := hi.out hx.1 hc
    obtain ⟨z,m,e⟩ := p164_l16 (F := F) t (cf.mono s)
      (fun y hy => df y ⟨s (Ioo_subset_Icc_self hy),hy.2.ne⟩)
    exact ⟨z,⟨s (Ioo_subset_Icc_self m),m.2.ne⟩,.inr m,by rw [slope_comm,slope_def_field,e]⟩
  · have s := hi.out hc hx.1
    obtain ⟨z,m,e⟩ := p164_l16 (F := F) t (cf.mono s)
      (fun y hy => df y ⟨s (Ioo_subset_Icc_self hy),hy.1.ne'⟩)
    exact ⟨z,⟨s (Ioo_subset_Icc_self m),m.1.ne'⟩,.inl m,by rw [slope_def_field,e]⟩

theorem transferLimit (h : Limit I F c L)
    (k : ∀ x ∈ I \ {c}, ∃ z ∈ I \ {c}, Between c x z ∧ F z = g x) : Limit I g c L := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,u⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε he
  refine ⟨δ,hδ,fun x hx r => ?_⟩
  obtain ⟨z,m,t,e⟩ := k x hx
  rw [← e]
  exact u m ((show dist z c < dist x c by simpa [Real.dist_eq] using t.closer).trans r)

theorem removePoint (hi : I.OrdConnected) (hc : c ∈ I) (cf : ContinuousOn f I)
    (df : ∀ z ∈ I \ {c}, HasDerivAt f (F z) z) (t : Limit I F c L) :
    HasDerivWithinAt f L I c :=
  hasDerivWithinAt_iff_tendsto_slope.mpr (transferLimit t
    (fun _ hx => secantPoint hi cf df hc hx))

theorem proposition_4_2_10 (ab : a < b) (df : InteriorD f F a b) :
    (ContinuousOn f (Ico a b) → Limit (Ioo a b) F a L → HasDerivWithinAt f L (Ico a b) a) ∧
    (ContinuousOn f (Ioc a b) → Limit (Ioo a b) F b L → HasDerivWithinAt f L (Ioc a b) b) := by
  have l : Ico a b \ {a} = Ioo a b := by
    ext x; simp only [Set.mem_sdiff,mem_Ico,mem_singleton_iff,mem_Ioo]; constructor <;> grind
  have r : Ioc a b \ {b} = Ioo a b := by
    ext x; simp only [Set.mem_sdiff,mem_Ioc,mem_singleton_iff,mem_Ioo]; constructor <;> grind
  constructor
  · intro h t
    apply removePoint (F := F) ordConnected_Ico ⟨le_rfl,ab⟩ h
    · rw [l]; exact df
    · simpa only [Limit,punct,l,sdiff_singleton_eq_self (show a ∉ Ioo a b by simp)] using t
  · intro h t
    apply removePoint (F := F) ordConnected_Ioc ⟨ab,le_rfl⟩ h
    · rw [r]; exact df
    · simpa only [Limit,punct,r,sdiff_singleton_eq_self (show b ∉ Ioo a b by simp)] using t
abbrev ExtendSlopesToEitherEnd := @proposition_4_2_10

abbrev exercise_4_2_13_a := @proposition_4_2_10
abbrev EndpointProofByInteriorSecants := @exercise_4_2_13_a

theorem exercise_4_2_13_b (hc : c ∈ Ioo a b) (cf : ContinuousOn f (Ioo a b))
    (df : ∀ x ∈ Ioo a b \ {c}, HasDerivAt f (F x) x) (t : Limit (Ioo a b) F c L) :
    HasDerivAt f L c :=
  (removePoint ordConnected_Ioo hc cf df t).hasDerivAt (isOpen_Ioo.mem_nhds hc)
abbrev FillInteriorDerivative := @exercise_4_2_13_b

theorem interiorIcc {z : ℝ} (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (t : Between c x z) :
    z ∈ Ioo a b :=
  t.elim (fun u => ⟨hc.1.trans_lt u.1,u.2.trans_le hx.2⟩)
    (fun u => ⟨hx.1.trans_lt u.1,u.2.trans_le hc.2⟩)

theorem exercise_4_2_4 (ab : a < b) (df : DerivativesOn f F (Icc a b)) (hc : c ∈ Icc a b) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo a b \ {c}) ∧ Tendsto u atTop (𝓝 c) ∧
      Tendsto (F ∘ u) atTop (𝓝 (F c)) := by
  obtain ⟨v,m,t⟩ := proposition_3_1_2.mp (clusterIoo ab hc)
  have vm (n) : v n ∈ Icc a b \ {c} := ⟨Ioo_subset_Icc_self (m n).1,(m n).2⟩
  have h (n) : ∃ z, Between c (v n) z ∧ F z = slope f c (v n) := by
    have s := ordConnected_Icc (a := a) (b := b)
    rcases (show v n ≠ c from (m n).2).lt_or_gt with l|l
    · obtain ⟨z,hz,_,e⟩ := segmentIncrement s df (vm n).1 hc l
      exact ⟨z,.inr hz,by rw [slope_comm,slope_def_field,e,mul_div_cancel_right₀ _
        (sub_ne_zero.mpr l.ne')]⟩
    · obtain ⟨z,hz,_,e⟩ := segmentIncrement s df hc (vm n).1 l
      exact ⟨z,.inl hz,by rw [slope_def_field,e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr l.ne')]⟩
  choose u hu eq using h
  refine ⟨u,fun n => ⟨interiorIcc hc (vm n).1 (hu n),(hu n).ne⟩,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp t ε he] with i hi
    exact (show dist (u i) c < dist (v i) c by simpa [Real.dist_eq] using (hu i).closer).trans hi
  · have ht := withinSeq.mp (hasDerivWithinAt_iff_tendsto_slope.mp (df c hc)) v vm t
    exact ht.congr' (Eventually.of_forall fun i => (eq i).symm)
abbrev DerivativeReturningSequence := @exercise_4_2_4

theorem p169_l71 (hc : c ∈ Ioo a b) (dg : InteriorD g G a b) (zg : g c = 0)
    (ng : ∀ x ∈ Ioo a b \ {c}, G x ≠ 0) : ∀ x ∈ Ioo a b \ {c}, g x ≠ 0 := by
  intro x hx hz
  obtain ⟨z,m,_,e⟩ := secantPoint ordConnected_Ioo (HasDerivAt.continuousOn dg)
    (F := G) (fun y hy => dg y hy.1) hc hx
  exact ng z m (by simpa [slope_def_field,zg,hz] using e)
abbrev DenominatorHasIsolatedZero := @p169_l71

theorem exercise_4_2_9 (hc : c ∈ Ioo a b) (df : InteriorD f F a b) (dg : InteriorD g G a b)
    (zf : f c = 0) (zg : g c = 0) (ng : ∀ x ∈ Ioo a b \ {c}, G x ≠ 0)
    (t : Limit (Ioo a b) (fun x => F x/G x) c L) :
    Limit (Ioo a b) (fun x => f x/g x) c L := by
  have nz := p169_l71 hc dg zg ng
  apply transferLimit t
  intro x hx
  have step {u v} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h : u < v) :
      ∃ z ∈ Ioo u v, (f v-f u)*G z = F z*(g v-g u) := by
    have s := ordConnected_Ioo.out hu hv
    exact theorem_4_2_5 h ((HasDerivAt.continuousOn df).mono s)
      (fun z m => df z (s (Ioo_subset_Icc_self m))) ((HasDerivAt.continuousOn dg).mono s)
      (fun z m => dg z (s (Ioo_subset_Icc_self m)))
  have aux : ∃ z, Between c x z ∧ f x*G z = F z*g x := by
    rcases (show x ≠ c from hx.2).lt_or_gt with h|h
    · obtain ⟨z,m,e⟩ := step hx.1 hc h
      exact ⟨z,.inr m,by simpa [zf,zg] using e⟩
    · obtain ⟨z,m,e⟩ := step hc hx.1 h
      exact ⟨z,.inl m,by simpa [zf,zg] using e⟩
  obtain ⟨z,m,e⟩ := aux
  have hz : z ∈ Ioo a b \ {c} := ⟨m.inside ordConnected_Ioo hc hx.1,m.ne⟩
  exact ⟨z,hz,m,(div_eq_div_iff (ng z hz) (nz x hx)).mpr e.symm⟩
abbrev VanishingQuotientByCauchy := @exercise_4_2_9

end Lebl.BasicAnalysis1.Chapter04
