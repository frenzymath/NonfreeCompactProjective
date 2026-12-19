import Paper.BooleanAlgebra.CodeRepresentation
import Paper.BooleanAlgebra.DenseSubalgebra
import Paper.BooleanAlgebra.TermHomCompatibility

/-! # Transporting a dense ordinary representation by a Boolean isomorphism

Source: the completion and interval identifications in Proposition 7.21, pp. 56–57
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.CodeRepresentation

universe u v w w'

/-- Isomorphic ambient Boolean algebras have the same dense ordinary representations.

Source: Proposition 7.21, pp. 56–57. Take the image subalgebra and pull its code
assignment back by the restricted isomorphism. Order isomorphisms preserve positive
elements and order, so density transfers. They preserve all Boolean operations;
induction on terms and injectivity therefore transfer every equation. The code
itself is unchanged, so finiteness transfers as well. -/
theorem exists_dense_representation_of_orderIso
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}}
    {B : Type w} {C : Type w'} [BooleanAlgebra B] [BooleanAlgebra C]
    (e : B ≃o C) (S : BooleanSubalgebra B) (hS : IsDenseSubalgebra S)
    (c : Assignment I A S) (hc : IsOrdinary c) (hfin : ∀ a, (c a).IsFinite) :
    ∃ (T : BooleanSubalgebra C) (d : Assignment I A T),
      IsDenseSubalgebra T ∧ IsOrdinary d ∧ ∀ a, (d a).IsFinite := by
  let T := S.map (e : BoundedLatticeHom B C)
  let back : T → S := fun a ↦ ⟨e.symm a, (BooleanSubalgebra.mem_map_equiv).mp a.property⟩
  let f : BoundedLatticeHom T S :=
    { toFun := back
      map_sup' := fun a b ↦ Subtype.ext (by exact map_sup e.symm (a : C) (b : C))
      map_inf' := fun a b ↦ Subtype.ext (by exact map_inf e.symm (a : C) (b : C))
      map_top' := Subtype.ext (map_top e.symm)
      map_bot' := Subtype.ext (map_bot e.symm) }
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val h)
  refine ⟨T, fun a ↦ c (f a), ?_, ?_, fun a ↦ hfin (f a)⟩
  · intro x hx
    have hpos : ⊥ < e.symm x := by simpa only [map_bot] using e.symm.strictMono hx
    obtain ⟨b, hb, hbp, hbx⟩ := hS (e.symm x) hpos
    refine ⟨e b, BooleanSubalgebra.mem_map_of_mem _ hb, ?_, ?_⟩
    · simpa only [map_bot] using e.strictMono hbp
    · simpa only [e.apply_symm_apply] using e.monotone hbx
  · intro n x y hs t t'
    have h := hc (fun i ↦ f (x i)) (fun i ↦ f (y i)) hs t t'
    simpa only [← BooleanTerm.eval_hom, hf.eq_iff] using h

end Paper.CodeRepresentation
