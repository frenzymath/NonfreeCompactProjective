import Paper.BooleanAlgebra.InsertionChainIndexFacts
import Paper.BooleanAlgebra.InsertionProperties

universe u

namespace Paper

/-- The adjacent chain map preserves arbitrary joins.

Source: Proposition 7.3 and Definition 7.6, pp. 44--49 of
`literature/nonfree_tree_algebra_lecture.pdf`. Transport the old-map conclusion
of Proposition 7.3 through the two equalities in the chain-step record.
-/
theorem InsertionChainStep.map_sSup {F : TestFamily.{u}}
    {S T : InsertionStage.{u}} {γ : F.Index}
    {f : BoundedLatticeHom S.Carrier T.Carrier} (step : InsertionChainStep S T γ f)
    (X : Set S.Carrier) : f (sSup X) = sSup (f '' X) := by
  rcases step with ⟨p, hT, hf⟩
  subst T
  subst f
  exact (booleanInsertion_properties p).2.1.2 X

/-- Every recorded stage embedding preserves arbitrary joins.

Source: Proposition 7.3, Lemma 7.10, and the insertion-chain construction,
pp. 44--49 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Induct on the target stage. Identity maps preserve joins. At a successor,
factor an earlier map through its predecessor and use the induction hypothesis
and Proposition 7.3. At a limit `δ`, suppose the image of a join exceeds the
join of the images. A positive dense element below the Boolean remainder comes
from a stage `γ < δ`. Choose a common stage `η = max α γ < δ`. Injectivity of
the map from `η` to `δ` reflects disjointness. Thus the transported dense element
is disjoint from every image of a member of the original set at `η`. The
induction hypothesis makes it disjoint from the image of the original join.
But its final image is positive and lies below that join image, a contradiction.
This proof uses the recorded dense union and works also for trivial stages.
-/
theorem InsertionChain.embedding_map_sSup {F : TestFamily.{u}} (K : InsertionChain F) :
    ∀ {α β : InsertionChainIndex F} (h : α ≤ β) (X : Set (K.stage α).Carrier),
      K.embedding h (sSup X) = sSup (K.embedding h '' X) := by
  classical
  suffices H : ∀ β : InsertionChainIndex F, ∀ α (h : α ≤ β)
      (X : Set (K.stage α).Carrier), K.embedding h (sSup X) = sSup (K.embedding h '' X) by
    intro α β h X
    exact H β α h X
  apply InsertionChainIndex.induction F
  · intro α h X
    have heq : α = ↑(InsertionChainIndex.zero F) :=
      le_antisymm h (InsertionChainIndex.zero_le F α)
    subst α
    rw [K.embedding_id]
    simp
  · intro γ ih α h X
    by_cases hαγ : α ≤ (γ : InsertionChainIndex F)
    · have hγ : (γ : InsertionChainIndex F) ≤ InsertionChainIndex.succ F γ :=
        Order.le_succ _
      rw [K.embedding_comp hαγ hγ]
      change K.embedding hγ (K.embedding hαγ (sSup X)) = _
      rw [ih α hαγ X, (K.successor γ).map_sSup]
      simp only [BoundedLatticeHom.coe_comp, Set.image_image, Function.comp_def]
    · have heq : α = InsertionChainIndex.succ F γ :=
        le_antisymm h (Order.succ_le_of_lt (lt_of_not_ge hαγ))
      subst α
      rw [K.embedding_id]
      simp
  · intro δ hδ ih α h X
    by_cases heq : α = δ
    · subst α
      rw [K.embedding_id]
      simp
    have hαδ : α < δ := lt_of_le_of_ne h heq
    apply le_antisymm
    · by_contra hle
      have hpos : ⊥ < K.embedding h (sSup X) ⊓ (sSup (K.embedding h '' X))ᶜ := by
        apply bot_lt_iff_ne_bot.mpr
        intro hz
        exact hle (disjoint_compl_right_iff.mp (disjoint_iff.mpr hz))
      obtain ⟨d, hd, hdpos, hdle⟩ := K.stage_dense δ _ hpos
      obtain ⟨γ, hγδ, a, ha, had⟩ := K.limit_union δ hδ d hd
      let η := max α γ
      have hηδ : η < δ := max_lt hαδ hγδ
      have hαη : α ≤ η := le_max_left _ _
      have hγη : γ ≤ η := le_max_right _ _
      let b := K.embedding hγη a
      have hbd : K.embedding hηδ.le b = d := by
        rw [← BoundedLatticeHom.comp_apply, ← K.embedding_comp]
        exact had
      have hdisj : Disjoint b (sSup (K.embedding hαη '' X)) := by
        apply disjoint_sSup_iff.mpr
        rintro _ ⟨x, hx, rfl⟩
        apply disjoint_iff.mpr
        apply K.embedding_injective hηδ.le
        rw [map_inf, map_bot, hbd]
        have hcomp : K.embedding hηδ.le (K.embedding hαη x) = K.embedding h x := by
          rw [← BoundedLatticeHom.comp_apply, ← K.embedding_comp]
        rw [hcomp]
        exact disjoint_iff.mp
          (disjoint_compl_left.mono_left (hdle.trans inf_le_right) |>.mono_right
            (le_sSup (Set.mem_image_of_mem _ hx)))
      rw [← ih η hηδ α hαη X] at hdisj
      have hz : d ⊓ K.embedding h (sSup X) = ⊥ := by
        have hb := congrArg (K.embedding hηδ.le) (disjoint_iff.mp hdisj)
        rw [map_inf, map_bot, hbd] at hb
        have hcomp : K.embedding hηδ.le (K.embedding hαη (sSup X)) =
            K.embedding h (sSup X) := by
          rw [← BoundedLatticeHom.comp_apply, ← K.embedding_comp]
        rwa [hcomp] at hb
      exact (ne_of_gt hdpos) ((inf_eq_left.mpr (hdle.trans inf_le_left)).symm.trans hz)
    · exact sSup_le fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact OrderHomClass.monotone (K.embedding h) (le_sSup hx)

end Paper
