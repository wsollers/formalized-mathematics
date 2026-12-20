import Lebl.BasicAnalysis2.Chapter10.Exceptional

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Filter Set Metric
open scoped Topology Classical

variable {ι : Type} [Fintype ι] {f : X ι → ℝ}
abbrev symCube (ι : Type) := Icc (-1 : X ι) 1

theorem p093_l40 {s : Set (X ι)} (hs : IsCompact s) (h : Limited s f) :
    BddBelow (range (L s f)) ∧ BddAbove (range (L s f)) ∧
    BddBelow (range (U s f)) ∧ BddAbove (range (U s f)) := by
  obtain ⟨a,b⟩ := boundedSums hs h
  obtain ⟨C,_,k⟩ := h
  have d := proposition_10_1_2 (f := f) hs (m := -C) (M := C) (fun x hx => abs_le.mp (k x hx))
  exact ⟨⟨_,forall_mem_range.mpr fun P => (d P).1⟩,a,b,
    ⟨_,forall_mem_range.mpr fun P => (d P).2.2⟩⟩
abbrev BothSumRangesBounded := @p093_l40 -- 93:39-42 The two nonempty sets of weighted sums lie in a common bounded interval.

theorem exercise_10_1_5 [Nonempty ι] :
    Riemann (symCube ι) (Chi {0}) ∧ RInt (symCube ι) (Chi {0}) = 0 := by
  let s := symCube ι
  let f : X ι → ℝ := Chi {0}
  have b : Limited s f := chiBound _ _
  have l : 0 ≤ lower s f := by
    have k := proposition_10_1_6 (f := f) (m := 0) (M := 1) (show IsCompact s from isCompact_Icc)
      (fun x _ => by by_cases h : x = 0 <;> simp [f,Chi,p123_l08,h])
    simpa using k.1
  have u : upper s f ≤ 0 := by
    by_contra! v
    have c : Tendsto (fun r : ℝ => (2*r)^Fintype.card ι) (𝓝[>] 0) (𝓝 0) := by
      simpa [Fintype.card_ne_zero] using
        (show ContinuousWithinAt (fun r : ℝ => (2*r)^Fintype.card ι) (Ioi 0) 0 by fun_prop).tendsto
    obtain ⟨r,hr,h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (c.eventually (gt_mem_nhds v))).exists
    change 0 < r at hr
    let P : Grid ι := Finset.univ.biUnion fun i => {(i,-r),(i,r)}
    let D := Icc (fun _ : ι => -r) (fun _ => r)
    have z : volume.real D = (2*r)^Fintype.card ι := by
      rw [(volumes (a := fun _ : ι => -r) (b := fun _ => r)
        (fun _ => neg_le_self hr.le)).1]
      simp [BoxVolume,p091_l17,two_mul]
    obtain ⟨i,e⟩ := sumStep (show IsCompact s from isCompact_Icc) P f sSup
    have j : Integrable (Chi D) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
    have w : s.indicator (step s P f sSup) ≤ᵐ[volume] Chi D := by
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        apply csSup_le ⟨_,mem_image_of_mem f (inCell P hx)⟩
        rintro _ ⟨y,hy,rfl⟩
        by_cases m : y = 0
        · subst y
          have cut (i : ι) : -r ≤ x i ∧ x i ≤ r := by
            have a := hy.2 ⟨(i,-r),Finset.mem_biUnion.mpr ⟨i,by simp,by simp⟩⟩
            have b := hy.2 ⟨(i,r),Finset.mem_biUnion.mpr ⟨i,by simp,by simp⟩⟩
            simp [half,code,left] at a b
            split_ifs at a b <;> constructor <;> linarith
          have xd : x ∈ D := ⟨fun i => (cut i).1,fun i => (cut i).2⟩
          simp [f,Chi,p123_l08,xd]
        by_cases xd : x ∈ D <;> simp [f,Chi,p123_l08,m,xd]
      by_cases xd : x ∈ D <;> simp [hx,Chi,p123_l08,xd]
    have q := integral_mono_ae (i.integrable_indicator measurableSet_Icc) j w
    rw [integral_indicator measurableSet_Icc,e,Chi,p123_l08,
      integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_one,z] at q
    exact (show (2*r)^Fintype.card ι < upper s f from h).not_ge
      ((bracket isCompact_Icc b P).2.2.trans q)
  have k := (bracket isCompact_Icc b ∅).2.1
  exact ⟨⟨isCompact_Icc,b,k.antisymm (u.trans l)⟩,(k.trans u).antisymm l⟩
abbrev PointSpikeByGrid := @exercise_10_1_5 -- 101:14-17 Cut every axis at plus and minus a small radius. Only cells in the small cube can have positive upper height.

lemma negateCube (x : X ι) : -x ∈ symCube ι ↔ x ∈ symCube ι := by
  simp only [symCube,mem_Icc,neg_le_neg_iff,neg_le]; simp [and_comm]

theorem exercise_10_1_13 (h : Riemann (symCube ι) f)
    (odd : ∀ x ∈ symCube ι, f x = -f (-x)) : RInt (symCube ι) f = 0 := by
  let s := symCube ι
  have reflect (P : Grid ι) : ∃ Q, L s f P ≤ -U s f Q ∧ -L s f Q ≤ U s f P := by
    let Q := P.image fun w => (w.1,-w.2)
    have sub (x : X ι) (hx : ∀ w : ↥P, x w.val.1 ≠ w.val.2) :
        ∀ y ∈ cell s Q (-x), -y ∈ cell s P x := by
      intro y hy
      refine ⟨(negateCube y).mpr hy.1,fun w => ?_⟩
      have k := hy.2 ⟨(w.val.1,-w.val.2),Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩⟩
      have a := hx w
      simp [half,code,left] at k ⊢
      split_ifs at k ⊢ <;> grind
    have e : Neg.neg ⁻¹' s = s := Set.ext negateCube
    have comp (A : Set ℝ → ℝ) :
        IntegrableOn (fun x => step s Q f A (-x)) s ∧
        (∫ x in s, step s Q f A (-x)) = DarbouxSum s Q f A := by
      obtain ⟨r,p⟩ := sumStep h.1 Q f A
      have m := (Homeomorph.neg (X ι)).measurableEmbedding
      have n := Measure.measurePreserving_neg (volume : Measure (X ι))
      have a := (n.integrableOn_comp_preimage m).mpr r
      have b := m.setIntegral_map (μ := volume) (step s Q f A) s
      change IntegrableOn _ (Neg.neg ⁻¹' s) at a
      change (∫ x in s, step s Q f A x ∂Measure.map Neg.neg volume) =
        ∫ x in Neg.neg ⁻¹' s, step s Q f A (-x) at b
      rw [e] at a
      rw [n.map_eq,e] at b
      exact ⟨a,b.symm.trans p⟩
    have lhs := sumStep h.1 P f sInf
    have rhs := sumStep h.1 P f sSup
    refine ⟨Q,?_,?_⟩
    · unfold L U
      rw [← lhs.2,← (comp sSup).2,← integral_neg]
      apply integral_mono_ae lhs.1 (comp sSup).1.neg
      filter_upwards [ae_restrict_mem h.1.measurableSet,ae_restrict_of_ae (walls P)] with x hx z
      apply le_neg.mpr
      apply csSup_le ⟨_,mem_image_of_mem f (inCell Q ((negateCube x).mpr hx))⟩
      rintro _ ⟨y,hy,rfl⟩
      rw [odd y hy.1]
      exact neg_le_neg (csInf_le (bounds h.2.1 (fun _ hu => hu.1)).1
        (mem_image_of_mem f (sub x z y hy)))
    unfold L U
    rw [← rhs.2,← (comp sInf).2,← integral_neg]
    apply integral_mono_ae (comp sInf).1.neg rhs.1
    filter_upwards [ae_restrict_mem h.1.measurableSet,ae_restrict_of_ae (walls P)] with x hx z
    apply neg_le.mp
    apply le_csInf ⟨_,mem_image_of_mem f (inCell Q ((negateCube x).mpr hx))⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [odd y hy.1]
    exact neg_le_neg (le_csSup (bounds h.2.1 (fun _ hu => hu.1)).2
      (mem_image_of_mem f (sub x z y hy)))
  have a : lower s f ≤ -upper s f := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    obtain ⟨Q,v,_⟩ := reflect P
    exact v.trans (neg_le_neg (bracket h.1 h.2.1 Q).2.2)
  have b : -lower s f ≤ upper s f := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    obtain ⟨Q,_,v⟩ := reflect P
    exact (neg_le_neg (bracket h.1 h.2.1 Q).1).trans v
  change lower s f = 0
  linarith [show lower s f = upper s f from h.2.2]
abbrev ReflectDarbouxGrids := @exercise_10_1_13 -- 102:35-39 Reflect every cut: opposite cells exchange the two signed envelopes, forcing their common value to vanish.

end Lebl.BasicAnalysis2.Chapter10
