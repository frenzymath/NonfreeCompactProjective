import Paper.BooleanAlgebra.CCCEmbedding
import Paper.BooleanAlgebra.Kernel
import Paper.BooleanRetraction
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# A split Boolean quotient as a literal retraction

Source: the image-subalgebra argument in the proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- The image of a section is an internally complete ccc subalgebra, and the induced
retraction has the same kernel as the original quotient.

Source: proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Set `D = s(Q)`. The map `s`, with codomain restricted to `D`, is an order
isomorphism with inverse the restriction of `q`, since `q s = id`. Define the retraction
by composing `q` with this isomorphism. The section equation makes it fix `D`. Transport
the supremum of the inverse image of each subset along the order isomorphism to obtain
its least upper bound in `D`. Nontriviality transfers along the isomorphism, and ccc
pulls back along the subtype embedding into `B`. Finally injectivity of the isomorphism
and preservation of bottom identify the two kernels.
-/
theorem exists_retraction_of_section {B Q : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra Q] [Nontrivial Q] (hB : BooleanAlgebra.IsCCC B)
    (q : BoundedLatticeHom B Q) (s : BoundedLatticeHom Q B)
    (hs : q.comp s = BoundedLatticeHom.id Q) :
    ∃ D : BooleanSubalgebra B,
      Nontrivial D ∧ (∀ S : Set D, ∃ d : D, IsLUB S d) ∧ BooleanAlgebra.IsCCC D ∧
        ∃ (p : BoundedLatticeHom B D) (e : Q ≃o D),
          IsBooleanRetraction D p ∧ booleanKernel p = booleanKernel q ∧
            ∀ x : Q, (e x : B) = s x := by
  have hqs (x : Q) : q (s x) = x := DFunLike.congr_fun hs x
  let D : BooleanSubalgebra B := BooleanSubalgebra.map s ⊤
  let e : Q ≃o D :=
    { toFun := fun x ↦ ⟨s x, ⟨x, trivial, rfl⟩⟩
      invFun := fun d ↦ q d.val
      left_inv := hqs
      right_inv := by
        rintro ⟨d, x, _, rfl⟩
        exact Subtype.ext (congrArg s (hqs x))
      map_rel_iff' := by
        intro x y
        change s x ≤ s y ↔ x ≤ y
        constructor
        · intro h
          simpa only [hqs] using OrderHomClass.mono q h
        · intro h
          exact OrderHomClass.mono s h }
  let p : BoundedLatticeHom B D := (e : BoundedLatticeHom Q D).comp q
  refine ⟨D, e.injective.nontrivial, ?_, ?_, p, e, ?_, ?_, fun _ ↦ rfl⟩
  · intro S
    refine ⟨e (sSup (e ⁻¹' S)), ?_, ?_⟩
    · intro d hd
      have hm : e.symm d ∈ e ⁻¹' S := by simpa using hd
      simpa using e.monotone (le_sSup hm)
    · intro d hd
      have hbound : sSup (e ⁻¹' S) ≤ e.symm d := by
        apply sSup_le
        intro x hx
        exact e.le_iff_le.mp (by simpa using hd hx)
      simpa using e.monotone hbound
  · exact BooleanAlgebra.isCCC_of_injective_inf_bot D.subtype Subtype.val_injective
      (map_bot D.subtype) (fun a b ↦ map_inf D.subtype a b) hB
  · intro d
    exact e.apply_symm_apply d
  · ext b
    change e (q b) = ⊥ ↔ q b = ⊥
    rw [← e.map_bot, e.injective.eq_iff]

end Paper
