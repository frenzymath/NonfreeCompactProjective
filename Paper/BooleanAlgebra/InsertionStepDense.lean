import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.InsertionProperties

/-! # The designated dense inclusion of a source-compatible insertion step

Source: Proposition 7.3, pp. 44--45 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Source-compatible insertion steps carry old designated dense elements into the new dense
algebra.
Source: Proposition 7.3, pp. 44--45.
Proof: replace the successor by the literal insertion output and use the old dense inclusion
from Proposition 7.3, evaluated on the given dense element. -/
theorem InsertionChainStep.map_dense {F : TestFamily.{u}}
    {A B : InsertionStage.{u}} {γ : F.Index}
    {f : BoundedLatticeHom A.Carrier B.Carrier} (step : InsertionChainStep A B γ f)
    (hD : step.parameters.oldDense = A.dense) (a : A.Carrier) (ha : a ∈ A.dense) :
    f a ∈ B.dense := by
  rcases step with ⟨p, heq, hf⟩
  subst B
  cases hf
  obtain ⟨j, hj, _⟩ := (booleanInsertion_properties p).2.2.2.1
  have ha' : a ∈ p.oldDense := hD.symm ▸ ha
  have he := DFunLike.congr_fun hj (⟨a, ha'⟩ : p.oldDense)
  change (j ⟨a, ha'⟩ : (booleanInsertion p).Carrier) = (booleanInsertion p).old a at he
  exact he ▸ (j ⟨a, ha'⟩).property


end Paper
