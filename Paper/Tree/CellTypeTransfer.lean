import Paper.Tree.CellCriterion
import Paper.Tree.QuantifierFreeType

/-!
# Transfer of finite signed products by tree types

Source: the consequence of Lemma 3.14, pp. 16–17.
-/

namespace Paper

universe u v w w'

/-- Equal quantifier-free node types give the same zero test for any finite signed product.

Source: Lemma 3.14, pp. 16–17 of `literature/nonfree_tree_algebra_lecture.pdf`.
For each sign list, take the images of the positive and negative positions. Membership
of a tree term in the positive forced set is preserved: equality to a positive position,
or equality to a zeroth restriction of a positive branch, is preserved by the atomic
equality and branch formulas. Apply this to negative positions and to the two forbidden
restrictions of each positive branch. The total cell criterion then gives the same zero
status. Finite infima over images equal the original signed products, including repeated
entries; overlapping signs are handled by the total criterion itself.
-/
theorem Tree.signedProduct_zero_iff_of_qftp_eq
    {L : Set (Ordinal.{u})} {M : Set (Ordinal.{v})} (I : Tree L) (J : Tree M)
    {ι : Type w} (a : ι → I.Node) (b : ι → J.Node) (h : Tree.qftp a = Tree.qftp b)
    {κ : Type w'} [Fintype κ] (s : κ → ι) (eps : κ → Bool) :
    (Finset.univ.inf (fun k ↦ if eps k then I.generator (a (s k))
      else (I.generator (a (s k)))ᶜ)) = ⊥ ↔
    (Finset.univ.inf (fun k ↦ if eps k then J.generator (b (s k))
      else (J.generator (b (s k)))ᶜ)) = ⊥ := by
  classical
  let pos := Finset.univ.filter (fun k ↦ eps k = true)
  let neg := Finset.univ.filter (fun k ↦ ¬ eps k = true)
  let PA := pos.image (a ∘ s)
  let NA := neg.image (a ∘ s)
  let PB := pos.image (b ∘ s)
  let NB := neg.image (b ∘ s)
  let var (k : κ) : Tree.language.Term (ι ⊕ Empty) := .var (.inl (s k))
  let res (t : Tree.language.Term (ι ⊕ Empty)) (i : ℕ) (m : Fin 3) :
      Tree.language.Term (ι ⊕ Empty) := .func (.restrict i m) (fun _ ↦ t)
  let va (t : Tree.language.Term (ι ⊕ Empty)) := t.realize (Sum.elim a Empty.elim)
  let vb (t : Tree.language.Term (ι ⊕ Empty)) := t.realize (Sum.elim b Empty.elim)
  have heq (t r : Tree.language.Term (ι ⊕ Empty)) :
      va t = va r ↔ vb t = vb r := by
    let φ : Tree.QFFormula ι Empty :=
      ⟨t.equal r, (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF⟩
    have hh : φ ∈ Tree.qftp a ↔ φ ∈ Tree.qftp b := by rw [h]
    change (t.equal r).Realize (Sum.elim a Empty.elim) ↔
      (t.equal r).Realize (Sum.elim b Empty.elim) at hh
    simpa only [FirstOrder.Language.Formula.realize_equal] using hh
  have hbranch (t : Tree.language.Term (ι ⊕ Empty)) :
      (va t).length = Ordinal.omega0 ↔ (vb t).length = Ordinal.omega0 := by
    let r : Tree.language.Relations 1 := .omegaLevel
    let φ : Tree.QFFormula ι Empty :=
      ⟨r.formula (fun _ ↦ t), (FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isQF⟩
    have hh : φ ∈ Tree.qftp a ↔ φ ∈ Tree.qftp b := by rw [h]
    change (r.formula (fun _ ↦ t)).Realize (Sum.elim a Empty.elim) ↔
      (r.formula (fun _ ↦ t)).Realize (Sum.elim b Empty.elim) at hh
    rw [FirstOrder.Language.Formula.realize_rel,
      FirstOrder.Language.Formula.realize_rel] at hh
    exact hh
  have hforced (t : Tree.language.Term (ι ⊕ Empty)) :
      va t ∈ I.forcedSet PA ↔ vb t ∈ J.forcedSet PB := by
    constructor
    · rintro (ht | ⟨η, hη, hηbranch, i, ht⟩)
      · obtain ⟨k, hk, hkt⟩ := Finset.mem_image.mp ht
        exact Or.inl (Finset.mem_image.mpr ⟨k, hk, (heq (var k) t).mp hkt⟩)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hη
        exact Or.inr ⟨b (s k), Finset.mem_image.mpr ⟨k, hk, rfl⟩,
          (hbranch (var k)).mp hηbranch, i, (heq t (res (var k) i 0)).mp ht⟩
    · rintro (ht | ⟨η, hη, hηbranch, i, ht⟩)
      · obtain ⟨k, hk, hkt⟩ := Finset.mem_image.mp ht
        exact Or.inl (Finset.mem_image.mpr ⟨k, hk, (heq (var k) t).mpr hkt⟩)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hη
        exact Or.inr ⟨a (s k), Finset.mem_image.mpr ⟨k, hk, rfl⟩,
          (hbranch (var k)).mpr hηbranch, i, (heq t (res (var k) i 0)).mpr ht⟩
  have hneg : (∀ z ∈ NA, z ∉ I.forcedSet PA) ↔
      ∀ z ∈ NB, z ∉ J.forcedSet PB := by
    simp only [NA, NB, Finset.forall_mem_image, Function.comp_apply]
    exact forall₂_congr (fun k _ ↦ not_congr (hforced (var k)))
  have hpos : (∀ η ∈ PA, η.length = Ordinal.omega0 → ∀ i : ℕ,
      η.restrict i 1 ∉ I.forcedSet PA ∨ η.restrict i 2 ∉ I.forcedSet PA) ↔
      ∀ η ∈ PB, η.length = Ordinal.omega0 → ∀ i : ℕ,
        η.restrict i 1 ∉ J.forcedSet PB ∨ η.restrict i 2 ∉ J.forcedSet PB := by
    simp only [PA, PB, Finset.forall_mem_image, Function.comp_apply]
    exact forall₂_congr (fun k _ ↦ imp_congr (hbranch (var k))
      (forall_congr' (fun i ↦ or_congr (not_congr (hforced (res (var k) i 1)))
        (not_congr (hforced (res (var k) i 2))))))
  have hcell : I.signedCell PA NA ≠ ⊥ ↔ J.signedCell PB NB ≠ ⊥ := by
    rw [I.cell_nonzero_iff_total, J.cell_nonzero_iff_total]
    exact and_congr hneg hpos
  have hprodA : (Finset.univ.inf (fun k ↦ if eps k then I.generator (a (s k))
      else (I.generator (a (s k)))ᶜ)) = I.signedCell PA NA := by
    simp only [Tree.signedCell, PA, NA, pos, neg, Finset.inf_image,
      Function.comp_def, Finset.inf_ite]
  have hprodB : (Finset.univ.inf (fun k ↦ if eps k then J.generator (b (s k))
      else (J.generator (b (s k)))ᶜ)) = J.signedCell PB NB := by
    simp only [Tree.signedCell, PB, NB, pos, neg, Finset.inf_image,
      Function.comp_def, Finset.inf_ite]
  rw [hprodA, hprodB]
  simpa only [not_not] using not_congr hcell

end Paper
