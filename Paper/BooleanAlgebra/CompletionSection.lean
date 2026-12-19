import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.FixingDenseSubalgebra
import Paper.BooleanAlgebra.Sikorski

/-!
# Sections obtained from a dense lifting

Source: the section construction in the proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- A lifting of the dense algebra to a complete Boolean algebra extends to a section.

Source: proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`, using Theorem 6.11 and Lemma 6.13.

Proof: Identify the original algebra with the image of its completion embedding. Transport
the lifting to this image and extend it to the whole completion by Sikorski's theorem.
Composing the extension with the quotient fixes every element of the dense image. The
dense-fixing lemma makes this composite the identity. No infinite-join preservation is used.
-/
theorem exists_section_of_dense_lift {A B : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra B] (C : BooleanCompletionData A)
    (q : BoundedLatticeHom B C.Carrier) (j : BoundedLatticeHom A B)
    (hcomm : q.comp j = C.embedding) :
    ∃ s : BoundedLatticeHom C.Carrier B, q.comp s = BoundedLatticeHom.id C.Carrier := by
  classical
  let D : BooleanSubalgebra C.Carrier := BooleanSubalgebra.map C.embedding ⊤
  let i : A → D := fun a ↦ ⟨C.embedding a, ⟨a, trivial, rfl⟩⟩
  have hi : Function.Bijective i := by
    constructor
    · intro a b h
      exact C.embedding_injective (congrArg Subtype.val h)
    · rintro ⟨x, a, _, rfl⟩
      exact ⟨a, rfl⟩
  let e : A ≃o D :=
    { Equiv.ofBijective i hi with
      map_rel_iff' := by
        intro a b
        change C.embedding a ≤ C.embedding b ↔ a ≤ b
        rw [← inf_eq_left, ← map_inf, C.embedding_injective.eq_iff, inf_eq_left] }
  let f : BoundedLatticeHom D B := j.comp (e.symm : BoundedLatticeHom D A)
  obtain ⟨s, hs⟩ := BooleanAlgebra.sikorskiExtension D f
  refine ⟨s, eq_id_of_fixes_order_dense_subalgebra D ?_ (q.comp s) ?_⟩
  · simpa only [D, BooleanSubalgebra.coe_map, BooleanSubalgebra.coe_top,
      Set.image_univ] using C.orderDense
  · rintro _ ⟨a, _, rfl⟩
    have hsa := hs (e a)
    have hval : D.subtype (e a) = C.embedding a := rfl
    rw [hval] at hsa
    have hj : q (j a) = C.embedding a :=
      DFunLike.congr_fun hcomm a
    change q (s (C.embedding a)) = C.embedding a
    rw [hsa]
    change q (j (e.symm (e a))) = C.embedding a
    simpa only [e.symm_apply_apply] using hj

end Paper
