import Paper.BooleanAlgebra.CompletionCodeRepresentation

/-!
# Extending finite codes from a concrete dense subalgebra

Source: Lemma 7.15, printed p. 53, as applied at the end of Proposition 7.21,
printed p. 57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.CodeRepresentation

universe u v w

/-- Finite ordinary codes on a dense ccc subalgebra extend to its ambient complete algebra.

Source: Lemma 7.15 and its application in Proposition 7.21, printed pp. 53 and
57 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: view the ambient complete algebra as a completion of the subalgebra,
using the subtype homomorphism. The map is injective, and its range is dense
because membership in the subalgebra gives a preimage under this map. Apply
`completion_code_representation` to this specified completion. The extension
agrees with each old code, so it is finite on the original subalgebra. This
also covers a subsingleton algebra and does not change the alphabet or tree.
-/
theorem exists_extension_from_dense_subalgebra
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}}
    {C : Type w} [CompleteBooleanAlgebra C]
    (S : BooleanSubalgebra C) (hS : IsDenseSubalgebra S)
    (hccc : BooleanAlgebra.IsCCC S)
    (c : Assignment I A S) (hfinite : ∀ a, (c a).IsFinite)
    (hordinary : IsOrdinary c) :
    ∃ cHat : Assignment I A C,
      IsOrdinary cHat ∧ (∀ a : S, cHat a = c a) ∧ IsFiniteOnSubalgebra cHat S := by
  let D : BooleanCompletionData S :=
    { Carrier := C
      completeBooleanAlgebra := inferInstance
      embedding := S.subtype
      embedding_injective := Subtype.val_injective
      orderDense := by
        intro x hx
        obtain ⟨a, ha, hapos, hax⟩ := hS x hx
        exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, hapos, hax⟩ }
  obtain ⟨cHat, hord, hretain⟩ :=
    completion_code_representation c hfinite hordinary hccc D
  refine ⟨cHat, hord, hretain, ?_⟩
  intro a ha
  change (cHat (D.embedding ⟨a, ha⟩)).IsFinite
  rw [hretain]
  exact hfinite ⟨a, ha⟩

end Paper.CodeRepresentation
