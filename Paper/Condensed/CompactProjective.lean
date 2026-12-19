import Paper.Condensed.Free

/-!
# Compact projectivity of Mathlib's free objects on Stonean spaces

Restriction identifies condensed modules with coherent sheaves on Stonean.
Since all Stonean spaces are projective, these are also extensive sheaves.
Colimits of extensive sheaves with additive coefficients are computed
objectwise; forgetting modules preserves filtered colimits. Thus evaluation
at a Stonean preserves filtered colimits of size `u+1`. The free-evaluation
equivalence gives compactness, and Mathlib's surjectivity criterion for
epimorphisms on Stonean evaluations gives projectivity (Proposition 10.9).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section

namespace Paper


/-- Evaluation at a Stonean, factored through the two site equivalences so that
its preservation of filtered colimits follows from pointwise extensive colimits. -/
def stoneanEvaluation (S : Stonean.{u}) :
    CondensedAb.{u} ⥤ Type (u+1) :=
  (Condensed.StoneanCompHaus.equivalence (ModuleCat (ULift.{u+1} ℤ))).inverse ⋙
    (Presheaf.coherentExtensiveEquivalence
      (C := Stonean) (A := ModuleCat (ULift.{u+1} ℤ))).functor ⋙
    sheafToPresheaf (extensiveTopology Stonean) (ModuleCat (ULift.{u+1} ℤ)) ⋙
    (evaluation Stoneanᵒᵖ (ModuleCat (ULift.{u+1} ℤ))).obj (op S) ⋙
    forget (ModuleCat (ULift.{u+1} ℤ))

/-- Stonean evaluation preserves all filtered colimits of the native size. -/
theorem stoneanEvaluation_preserves (S : Stonean.{u}) :
    PreservesFilteredColimitsOfSize.{u+1,u+1} (stoneanEvaluation S) := by
  constructor
  intro J _ _
  dsimp only [stoneanEvaluation]
  infer_instance

/-- Proposition 10.9 in Mathlib's CondensedAb, for diagrams of size `u+1`. -/
theorem freeAb_compact_projective (S : Stonean.{u}) :
    IsFinitelyPresentable.{u+1} (Condensed.freeAb.obj S.toCondensed) ∧
      Projective (Condensed.freeAb.obj S.toCondensed) := by
  constructor
  · rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
    let e : coyoneda.obj (op (Condensed.freeAb.obj S.toCondensed)) ≅ stoneanEvaluation S :=
      NatIso.ofComponents (fun M ↦ (freeHomEval S.compHaus M).toIso) (by
        intro M N f
        ext g
        exact freeHomEval_naturality_right S.compHaus g f)
    have := stoneanEvaluation_preserves S
    constructor
    intro J _ _
    exact preservesColimitsOfShape_of_natIso e.symm
  · constructor
    intro M N f q _
    obtain ⟨m, hm⟩ := (CondensedMod.epi_iff_surjective_on_stonean _ q).mp
      inferInstance S (freeHomEval S.compHaus N f)
    refine ⟨(freeHomEval S.compHaus M).symm m, ?_⟩
    apply (freeHomEval S.compHaus N).injective
    rw [freeHomEval_naturality_right]
    simpa using hm

end Paper
