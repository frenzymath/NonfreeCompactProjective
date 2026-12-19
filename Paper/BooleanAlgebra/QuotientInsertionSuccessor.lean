import Paper.BooleanAlgebra.InsertionParametersExistence
import Paper.BooleanAlgebra.InsertionExtension
import Paper.BooleanAlgebra.InsertionProperties
import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.InsertionDenseSize
import Paper.BooleanAlgebra.DenseCompletionSize
import Paper.BooleanAlgebra.TestFamilyFactorSize
import Paper.BooleanAlgebra.TestFamilyFactorProperties

/-!
# The successor step of the simultaneous quotient recursion

Source: Lemma 8.8 and the successor paragraph of Theorem 8.2, printed pp. 61--62
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- Every killed element admits a successor carrying the old quotient and the factor lift,
with the designated old dense algebra and the specified factor generators. The complete
successor is ccc and has size at most the test-family cardinal, and its old map is complete.

Source: Definition 7.1, Proposition 7.3, Lemmas 8.6 and 8.8, pp. 42--45 and 60--62.
Choose the maximal disjoint family below the complement of the killed element using
`exists_insertionParameters`. The factor is nontrivial and Knaster and its copied generators
generate, by the countable coproduct properties. Lemma 8.8 gives the two homomorphisms and
both equations. Proposition 7.3 gives ccc, density, and the complete old embedding. Count the
successor dense generators and then its countable dense joins to obtain the size bound.
The regular old dense inclusion is the one from Proposition 7.3, transported along the
parameter's equality with the designated old dense algebra. This includes the killed point
zero: the insertion is then below one, not an idle insertion below zero. -/
theorem exists_quotientInsertionSuccessor (F : TestFamily.{u}) (γ : F.Index)
    {Q : Type v} [CompleteBooleanAlgebra Q] [Nontrivial Q]
    (S : InsertionStage.{u}) (hSdense : IsOrderDense (S.dense : Set S.Carrier))
    (hSccc : BooleanAlgebra.IsCCC S.Carrier) (hsize : Cardinal.mk S.Carrier ≤ F.lam)
    (q : BoundedLatticeHom S.Carrier Q) (iota : BoundedLatticeHom (F.G γ) Q)
    (b : S.Carrier) (hqb : q b = ⊥) :
    ∃ (p : BooleanInsertionParameters S.Carrier (F.G γ))
      (qplus : BoundedLatticeHom (booleanInsertion p).Carrier Q)
      (g : BoundedLatticeHom (F.G γ) (booleanInsertion p).Carrier),
      p.oldDense = S.dense ∧ p.generators = F.GGenerators γ ∧ p.element = bᶜ ∧
      qplus.comp (booleanInsertion p).old = q ∧ qplus.comp g = iota ∧
      BooleanAlgebra.IsCCC (booleanInsertion p).Carrier ∧
      IsOrderDense ((booleanInsertion p).dense : Set (booleanInsertion p).Carrier) ∧
      BooleanAlgebra.IsJoinPreservingEmbedding (booleanInsertion p).old ∧
      Cardinal.mk (booleanInsertion p).Carrier ≤ F.lam ∧
      ∃ j : BoundedLatticeHom S.dense (booleanInsertion p).dense,
        (booleanInsertion p).dense.subtype.comp j =
          (booleanInsertion p).old.comp S.dense.subtype ∧
        BooleanAlgebra.IsRegularEmbedding j := by
  have : Nontrivial (F.G γ) := F.G_nontrivial γ
  obtain ⟨p, hpA, hpX, hpb⟩ := exists_insertionParameters S.dense hSdense hSccc
    (F.G_isKnaster γ) (F.GGenerators γ) (F.GGenerators_generate γ) bᶜ
  obtain ⟨qplus, g, hqplus, hg⟩ :=
    BooleanAlgebra.insertionExtension p b hpb q iota hqb
  have hprop := booleanInsertion_properties p
  have hdenseSize : Cardinal.mk (booleanInsertion p).dense ≤ F.lam :=
    booleanInsertion_dense_cardinal_mk_le p F.uncountable.le F.power_aleph0
      hsize (F.cardinal_mk_G_le γ)
  have hsizePlus : Cardinal.mk (booleanInsertion p).Carrier ≤ F.lam :=
    BooleanAlgebra.cardinal_mk_le_of_dense hprop.1 _ hprop.2.2.1
      F.power_aleph0 hdenseSize
  refine ⟨p, qplus, g, hpA, hpX, hpb, hqplus, hg, hprop.1, hprop.2.2.1,
    hprop.2.1, hsizePlus, ?_⟩
  rw [← hpA]
  exact hprop.2.2.2.1

end Paper
