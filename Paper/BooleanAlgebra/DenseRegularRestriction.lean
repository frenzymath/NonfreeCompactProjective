import Paper.BooleanAlgebra.CompletionExtension

/-!
# Restricting complete Boolean embeddings to dense subalgebras

Source: Proposition 7.3, p. 45 of `literature/nonfree_tree_algebra_lecture.pdf`,
the regularity argument at the end of "The dense algebras".
-/

namespace Paper.BooleanAlgebra

/-- A complete embedding restricts regularly on an order dense Boolean subalgebra.

Source: Proposition 7.3, p. 45 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: A maximal antichain of the dense subalgebra has ambient supremum top.
Otherwise density supplies a positive subalgebra element below the complement of
that supremum, contradicting maximality. The complete embedding preserves this
supremum. Consequently any positive element in the target subalgebra meets one
image member, by distribution of meet over arbitrary joins. Injectivity and the
finite homomorphism laws preserve positivity and pairwise disjointness.
-/
theorem regularEmbedding_dense_restriction {C D : Type*}
    [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    (A : BooleanSubalgebra C) (hA : Paper.IsOrderDense (A : Set C))
    (E : BooleanSubalgebra D) (f : BoundedLatticeHom C D)
    (hf : IsJoinPreservingEmbedding f) (hmem : ∀ a ∈ A, f a ∈ E) :
    ∃ i : BoundedLatticeHom A E,
      E.subtype.comp i = f.comp A.subtype ∧ IsRegularEmbedding i := by
  classical
  let i : BoundedLatticeHom A E :=
    { toFun := fun a ↦ ⟨f a, hmem a a.property⟩
      map_sup' := fun a b ↦ Subtype.ext (by
        change f ((a : C) ⊔ (b : C)) = f a ⊔ f b
        exact map_sup f (a : C) (b : C))
      map_inf' := fun a b ↦ Subtype.ext (by
        change f ((a : C) ⊓ (b : C)) = f a ⊓ f b
        exact map_inf f (a : C) (b : C))
      map_top' := Subtype.ext (map_top f)
      map_bot' := Subtype.ext (map_bot f) }
  have hi : Function.Injective i := by
    intro a b hab
    exact Subtype.ext (hf.1 (congrArg Subtype.val hab))
  refine ⟨i, rfl, hi, ?_⟩
  intro M hM
  have hsup : sSup (A.subtype '' M) = ⊤ := by
    by_contra hne
    have hc : (sSup (A.subtype '' M))ᶜ ≠ ⊥ := fun h ↦ hne (compl_eq_bot.mp h)
    obtain ⟨a, ha, hapos, has⟩ := hA _ (bot_lt_iff_ne_bot.mpr hc)
    let aA : A := ⟨a, ha⟩
    have haposA : aA ≠ ⊥ := fun h ↦ hapos.ne' (congrArg Subtype.val h)
    obtain ⟨m, hm, ham⟩ := hM.2 aA haposA
    apply ham
    apply Subtype.ext
    apply le_bot_iff.mp
    calc
      a ⊓ (m : C) ≤ (sSup (A.subtype '' M))ᶜ ⊓ sSup (A.subtype '' M) :=
        inf_le_inf has (le_sSup ⟨m, hm, rfl⟩)
      _ = ⊥ := compl_inf_self _
  have himgsup : sSup (f '' (A.subtype '' M)) = ⊤ := by
    rw [← hf.2, hsup, map_top]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ hzero
    apply hM.1.1 a ha
    apply hi
    simpa only [map_bot] using hzero
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    apply disjoint_iff.mpr
    change i a ⊓ i b = ⊥
    have hdis : a ⊓ b = ⊥ :=
      disjoint_iff.mp (hM.1.2 ha hb (fun h ↦ hab (congrArg i h)))
    rw [← map_inf, hdis, map_bot]
  · intro b hb
    by_contra hnone
    have hzero : ∀ a ∈ M, (b : D) ⊓ f (a : C) = ⊥ := by
      intro a ha
      have hn : ¬ IsCompatible b (i a) := fun h ↦ hnone ⟨i a, ⟨a, ha, rfl⟩, h⟩
      exact congrArg Subtype.val (not_ne_iff.mp hn)
    have hbot : (b : D) = ⊥ := by
      calc
        (b : D) = (b : D) ⊓ sSup (f '' (A.subtype '' M)) := by rw [himgsup, inf_top_eq]
        _ = ⨆ y ∈ f '' (A.subtype '' M), (b : D) ⊓ y := inf_sSup_eq
        _ = ⊥ := by
          apply iSup_eq_bot.mpr
          intro y
          apply iSup_eq_bot.mpr
          rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact hzero a ha
    exact hb (Subtype.ext hbot)

end Paper.BooleanAlgebra
