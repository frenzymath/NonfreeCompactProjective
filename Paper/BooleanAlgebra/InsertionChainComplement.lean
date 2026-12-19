import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.InsertionInterval

/-! # The complementary interval in a recorded insertion step

Source: Proposition 7.3 and the seed step of Proposition 7.21, pp. 44--45
and 56 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The old map of a recorded chain step identifies its complementary intervals.

Source: Proposition 7.3, Lemma 7.19 and Proposition 7.21, pp. 44--45, 55--56.
Transport along the record's stage and old-map equalities. For a positive
complement apply the zero-intersection part of Lemma 7.19, since `¬u ∧ u=0`.
For a zero complement, both intervals are singletons and their unique map
commutes with the bottom-preserving old map. No other conclusion of the bundled
Proposition 7.3 is needed. -/
theorem InsertionChainStep.complementary_interval_iso {F : TestFamily.{u}}
    {S T : InsertionStage.{u}} {γ : F.Index}
    {f : BoundedLatticeHom S.Carrier T.Carrier} (step : InsertionChainStep S T γ f) :
    ∃ e : BooleanInterval step.parameters.elementᶜ ≃o
        BooleanInterval (f step.parameters.elementᶜ),
      ∀ a : BooleanInterval step.parameters.elementᶜ, (e a : T.Carrier) = f (a : S.Carrier) := by
  rcases step with ⟨p, hT, hf⟩
  subst T
  subst f
  by_cases hc : p.elementᶜ = ⊥
  · rw [hc, map_bot]
    let e : BooleanInterval (⊥ : S.Carrier) ≃o
        BooleanInterval (⊥ : (booleanInsertion p).Carrier) :=
      { toFun := fun _ ↦ ⊥
        invFun := fun _ ↦ ⊥
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_rel_iff' := by
          intro a b
          exact iff_of_true bot_le (le_of_eq (Subsingleton.elim a b)) }
    refine ⟨e, ?_⟩
    intro a
    have ha : a = ⊥ := Subsingleton.elim _ _
    rw [ha]
    exact (map_bot _).symm
  · exact (booleanInsertion_interval p p.elementᶜ (bot_lt_iff_ne_bot.mpr hc)).1
      compl_inf_eq_bot

end Paper
