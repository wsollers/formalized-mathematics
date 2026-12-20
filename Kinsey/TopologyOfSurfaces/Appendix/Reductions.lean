import Kinsey.TopologyOfSurfaces.Appendix.Quotients

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section

variable {ι G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]

lemma presentationValues {x : ι → G} {R : Relations ι} (h : Presents x R) : R G x :=
  (h G).1 (AddMonoidHom.id G)

lemma uniqueModel {x : ι → G} {y : ι → H} {R : Relations ι}
    (hx : Presents x R) (hy : Presents y R) : Nonempty (G ≃+ H) := by
  obtain ⟨f, hf, _⟩ := (hx H).2 y (presentationValues hy)
  obtain ⟨g, hg, _⟩ := (hy G).2 x (presentationValues hx)
  have l : g.comp f = AddMonoidHom.id G :=
    ((hx G).2 x (presentationValues hx)).unique
      (by intro i; rw [AddMonoidHom.comp_apply, hf, hg]) (fun _ => rfl)
  have r : f.comp g = AddMonoidHom.id H :=
    ((hy H).2 y (presentationValues hy)).unique
      (by intro i; rw [AddMonoidHom.comp_apply, hg, hf]) (fun _ => rfl)
  exact ⟨{ toFun := f, invFun := g, map_add' := map_add f,
           left_inv := fun a => DFunLike.congr_fun l a,
           right_inv := fun a => DFunLike.congr_fun r a }⟩

def firstSystem : Relations (Fin 12) := fun (A : Type) [AddCommGroup A] x =>
  x 0 - x 1 = 0 ∧ x 3 + x 4 = 0 ∧ x 4 + x 5 = 0 ∧ x 1 - x 7 + x 8 = 0 ∧
  x 8 - x 9 - x 10 = 0 ∧ x 5 + x 6 - x 11 = 0 ∧ x 10 - x 11 = 0 ∧
  x 0 - x 6 = 0 ∧ x 9 = 0 ∧ x 1 + x 2 = 0 ∧ x 2 + x 3 = 0

def firstValues (a : A) : Fin 12 → A :=
  ![a, a, -a, a, -a, a, a, (a+a)+a, a+a, 0, a+a, a+a]

lemma mapFirst (f : G →+ H) (a : G) : f ∘ firstValues a = firstValues (f a) := by
  funext i
  fin_cases i <;> simp [firstValues]

lemma firstRelations (a : A) : firstSystem A (firstValues a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [firstValues] <;> abel

lemma firstSolved (x : Fin 12 → A) : firstSystem A x → x = firstValues (x 0) := by
  rintro ⟨ab, de, ef, bhi, ijk, fgl, kl, ag, j, bc, cd⟩
  have b := (sub_eq_zero.mp ab).symm
  have c := (add_eq_zero_iff_neg_eq.mp bc).symm
  have d := (add_eq_zero_iff_neg_eq.mp cd).symm
  have e := (add_eq_zero_iff_neg_eq.mp de).symm
  have f := (add_eq_zero_iff_neg_eq.mp ef).symm
  have g := (sub_eq_zero.mp ag).symm
  have l := (sub_eq_zero.mp fgl).symm
  have k := sub_eq_zero.mp kl
  have i : x 8 = x 10 := by simpa [j] using sub_eq_zero.mp ijk
  have hi := add_eq_zero_iff_neg_eq.mp bhi
  rw [neg_sub] at hi
  have h := sub_eq_iff_eq_add.mp hi
  funext u
  fin_cases u <;> simp [firstValues, h, i, k, l, g, f, e, d, c, b, j]

lemma firstModel : Presents (firstValues (1 : ℤ)) firstSystem := by
  intro B _
  constructor
  · intro f
    rw [mapFirst]
    exact firstRelations _
  · intro x hx
    refine ⟨zmultiplesHom B (x 0), ?_, ?_⟩
    · intro i
      change (zmultiplesHom B (x 0) ∘ firstValues 1) i = x i
      rw [mapFirst, zmultiplesHom_apply, one_zsmul, ← firstSolved x hx]
    · intro f hf
      apply AddMonoidHom.ext_int
      simpa [firstValues] using hf 0

theorem exercise_a_11_1 :
    Presents (firstValues (1 : ℤ)) firstSystem ∧
    ∀ (G : Type) [AddCommGroup G] (x : Fin 12 → G), Presents x firstSystem →
      Nonempty (G ≃+ ℤ) ∧ IntegralRank G = 1 := by
  refine ⟨firstModel, ?_⟩
  intro B _ x hx
  obtain ⟨e⟩ := uniqueModel hx firstModel
  exact ⟨⟨e⟩, e.toIntLinearEquiv.finrank_eq.trans p257_l26.2.1⟩
abbrev TwelveGeneratorsGiveOneFreeFactor := exercise_a_11_1

def secondSystem : Relations (Fin 8) := fun (A : Type) [AddCommGroup A] x =>
  x 0 - x 4 = 0 ∧ x 5 + x 6 = 0 ∧ x 7 - x 5 - x 4 = 0 ∧ x 1 + x 7 = 0 ∧
    x 2 + x 3 = 0 ∧ x 1 - x 7 = 0 ∧ x 2 - 2 • x 3 = 0

def secondValues (a b d : A) : Fin 8 → A := ![a,b,-d,d,a,b-a,-(b-a),b]

lemma mapSecond (f : G →+ H) (a b d : G) :
    f ∘ secondValues a b d = secondValues (f a) (f b) (f d) := by
  funext i
  fin_cases i <;> simp [secondValues]

lemma secondRelations (a b d : A) (hb : 2 • b = 0) (hd : 3 • d = 0) :
    secondSystem A (secondValues a b d) := by
  rw [two_nsmul] at hb
  rw [three_nsmul] at hd
  refine ⟨?_, ?_, ?_, hb, ?_, ?_, ?_⟩
  · simp [secondValues]
  · simp [secondValues]
  · change b - (b-a) - a = 0
    abel
  · exact neg_add_cancel d
  · exact sub_self b
  · change -d - 2 • d = 0
    rw [two_nsmul, sub_eq_zero]
    exact add_eq_zero_iff_neg_eq.mp hd

lemma secondSolved (x : Fin 8 → A) (hx : secondSystem A x) :
    2 • x 1 = 0 ∧ 3 • x 3 = 0 ∧ x = secondValues (x 0) (x 1) (x 3) := by
  obtain ⟨ae, fg, hfe, bh, cd, bh', cd'⟩ := hx
  have e := (sub_eq_zero.mp ae).symm
  have h := (sub_eq_zero.mp bh').symm
  have c : x 2 = -x 3 := by rw [← add_eq_zero_iff_eq_neg]; exact cd
  have f : x 5 = x 1 - x 0 := by
    have hf := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hfe)
    rw [h, e] at hf
    rw [hf]; abel
  have g := (add_eq_zero_iff_neg_eq.mp fg).symm
  refine ⟨by simpa [two_nsmul,h] using bh, ?_, ?_⟩
  · rw [three_nsmul, ← two_nsmul, ← sub_eq_zero.mp cd', add_comm, cd]
  · funext i; fin_cases i <;> simp [secondValues, c, e, f, g, h]

abbrev Reduced := ℤ × ZMod 2 × ZMod 3
def generators : Fin 8 → Reduced := secondValues (1,0,0) (0,1,0) (0,0,1)

lemma secondModel : Presents generators secondSystem := by
  intro B _
  constructor
  · intro f
    have hb : (2 : ℕ) • ((0,1,0) : Reduced) = 0 := by
      ext <;> simp [two_nsmul] <;> decide
    have hd : (3 : ℕ) • ((0,0,1) : Reduced) = 0 := by
      ext <;> simp [three_nsmul] <;> decide
    rw [generators, mapSecond]
    exact secondRelations _ _ _ (by rw [← map_nsmul, hb, map_zero])
      (by rw [← map_nsmul, hd, map_zero])
  · intro x hx
    obtain ⟨hb, hd, he⟩ := secondSolved x hx
    let F := (zmultiplesHom B (x 0)).coprod
      ((sendResidue (x 1) hb).coprod (sendResidue (x 3) hd))
    have hF : F ∘ generators = x := by
      rw [generators, mapSecond]
      simpa [F] using he.symm
    have hf : ∀ i, F (generators i) = x i := congrFun hF
    refine ⟨F, hf, ?_⟩
    intro f hg
    have hv (i : Fin 8) : f (generators i) = F (generators i) := (hg i).trans (hf i).symm
    let L := AddMonoidHom.inl ℤ (ZMod 2 × ZMod 3)
    let R := AddMonoidHom.inr ℤ (ZMod 2 × ZMod 3)
    let U := AddMonoidHom.inl (ZMod 2) (ZMod 3)
    let V := AddMonoidHom.inr (ZMod 2) (ZMod 3)
    have hl : f.comp L = F.comp L := AddMonoidHom.ext_int (hv 0)
    have hu : (f.comp R).comp U = (F.comp R).comp U := cyclic_ext (hv 1)
    have hv' : (f.comp R).comp V = (F.comp R).comp V := cyclic_ext (hv 3)
    have hr : f.comp R = F.comp R := by
      simpa only [U, V, AddMonoidHom.coprod_unique] using
        congrArg₂ (fun p q => AddMonoidHom.coprod p q) hu hv'
    simpa only [L, R, AddMonoidHom.coprod_unique] using
      congrArg₂ (fun p q => AddMonoidHom.coprod p q) hl hr

theorem exercise_a_11_2 :
    Presents generators secondSystem ∧
    ∀ (G : Type) [AddCommGroup G] (x : Fin 8 → G), Presents x secondSystem →
      Nonempty (G ≃+ Reduced) ∧ IntegralRank G = 1 := by
  refine ⟨secondModel, ?_⟩
  intro B _ x hx
  obtain ⟨e⟩ := uniqueModel hx secondModel
  have hr : IntegralRank Reduced = 1 := by
    rw [theorem_a_8, p257_l26.2.1, finiteRankZero]
  exact ⟨⟨e⟩, e.toIntLinearEquiv.finrank_eq.trans hr⟩
abbrev EightGeneratorsGiveFreeAndTwoTorsionFactors := exercise_a_11_2

end
end Kinsey.TopologyOfSurfaces.Appendix
