import Paper.BooleanAlgebra.InitialScheduledStage
import Paper.BooleanAlgebra.ScheduledQuotientRecursion
import Paper.BooleanAlgebra.InsertionSchedule

/-!
# The insertion recursion carrying compatible quotient maps

Source: the initial, successor and limit constructions in the proof of Theorem 8.2,
pp. 61--62 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

namespace Paper

/-- The scheduled insertion recursion supplies compatible maps, factor lifts, a killed
cover of the unit, and an insertion complementary to every positive final kernel element.

Source: proof of Theorem 8.2, pp. 61--62 of
`literature/nonfree_tree_algebra_lecture.pdf`, with scheduling as in Definition 8.7.

Proof: Fix the pair-reservation injection before the recursion. Start with the powerset
of a universe-lifted countable set and its finite/cofinite subalgebra. This subalgebra is
countable and order dense: every nonempty set contains a singleton. The powerset is
complete and ccc, since the least natural number of each member of a disjoint positive
family distinguishes its members. Extend the cofinite filter to a free ultrafilter and
use its two-valued homomorphism, followed by the canonical map from the two-element
algebra to `T.Q`, as the initial quotient. It kills every singleton, whose join is one.

Build the stages, designated dense algebras, complete transition embeddings and quotient
maps together by transfinite recursion. At each constructed stage enumerate precisely
its elements that have not appeared earlier, using the cardinal bound of Lemma 8.6.
Assign the corresponding pair-reservation turns as in Definition 8.7. Its inequality
ensures that each assigned element is already present at its turn, and injectivity
ensures that at most one element is assigned to a turn. At turn `gamma`, take the
assigned element as `b_gamma` if it is positive and has quotient image zero; otherwise
take zero. Insert `F.G gamma` below its complement. Its quotient image is one, so this
complement is positive because `T.Q` is nontrivial. Lemma 8.8 supplies both the extended
quotient and a unital factor lift with composite `T.factorToQ gamma`. Proposition 7.3
preserves ccc, order density and completeness of the stage maps. Choose the insertion
parameters with exactly the current designated old dense algebra and the specified
factor generators.

At a nonzero limit take the directed union of the earlier dense algebras and its
completion as in the well-formed-chain construction. The earlier complete algebras embed
compatibly in this completion. Their union is a Boolean subalgebra: any finite collection
of elements lies in a common earlier stage. The compatible quotient maps define a
homomorphism on this union, and Sikorski's theorem extends it to the limit completion
because `T.Q` is complete. The extension still agrees with each earlier map. Thus the
recursion produces the displayed compatibility through the final index as well.

Transport each successor factor lift to the final stage; compatibility gives the stated
factor equations. Transport the initial singletons there to obtain `a`. Complete stage
embeddings preserve their join one, and compatibility makes every `a n` have image zero.
Finally Lemma 8.6 and the schedule say that every final element has a turn below the
final index. For positive `b` of final quotient image zero, its representative at that
turn has the same quotient image, by compatibility, and is positive by injectivity of
the stage embedding. The successor rule therefore inserts at the complement of this
representative. Boolean stage embeddings preserve complements, giving exactly the last
displayed equation. This construction uses no omission property of the test family and
does not yet construct a section or retraction.
-/
theorem exists_scheduledInsertionQuotient (F : TestFamily.{u})
    (T : TargetData.{u, u, u} F) [Nontrivial T.Q] :
    ∃ K : InsertionChain F,
      (K.initial.dense : Set K.initial.Carrier).Countable ∧
        ∃ q : ∀ α : InsertionChainIndex F,
            BoundedLatticeHom (K.stage α).Carrier T.Q,
          (∀ {α β : InsertionChainIndex F} (h : α ≤ β),
            (q β).comp (K.embedding h) = q α) ∧
          ∃ g : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) (K.stage ⊤).Carrier,
            (∀ γ, (q ⊤).comp (g γ) = T.factorToQ γ) ∧
            ∃ a : ℕ → (K.stage ⊤).Carrier,
              (⨆ n, a n) = ⊤ ∧ (∀ n, q ⊤ (a n) = ⊥) ∧
                ∀ b : (K.stage ⊤).Carrier, ⊥ < b → q ⊤ b = ⊥ →
                  ∃ γ : F.Index,
                    (K.embedding (show (γ : InsertionChainIndex F) ≤ ⊤ from le_top)
                      (K.successor γ).parameters.element)ᶜ = b := by
  classical
  obtain ⟨S, q0, a0, hcount, hSdense, hSccc, ha0, hq0⟩ :=
    exists_initial_scheduled_stage F T
  have hsize0 : Cardinal.mk S.dense ≤ F.lam :=
    (Cardinal.mk_le_aleph0_iff.mpr hcount.to_subtype).trans F.uncountable.le
  obtain ⟨τ, hτ, _⟩ := exists_insertionChain_schedule.{u, u} F
  obtain ⟨K, hinit, e0, q, hqzero, hq, hlift, hsize, hrule⟩ :=
    exists_scheduledQuotientRecursion F S hSdense hSccc hsize0 q0 T.factorToQ τ hτ
  have hKcount : (K.initial.dense : Set K.initial.Carrier).Countable := by
    exact hinit.symm ▸ hcount
  choose g hg using hlift
  let gfinal (γ : F.Index) : BoundedLatticeHom (F.G γ) (K.stage ⊤).Carrier :=
    (K.embedding le_top).comp (g γ)
  refine ⟨K, hKcount, q, hq, gfinal, ?_,
    (fun n ↦ K.embedding le_top (e0 (a0 n))), ?_, ?_, ?_⟩
  · intro γ
    apply BoundedLatticeHom.ext
    intro x
    exact (DFunLike.congr_fun (hq le_top) (g γ x)).trans (DFunLike.congr_fun (hg γ) x)
  · calc
      (⨆ n, K.embedding le_top (e0 (a0 n))) =
          K.embedding le_top (⨆ n, e0 (a0 n)) := by
        simpa only [← Set.range_comp', sSup_range] using
          (K.embedding_map_sSup le_top (Set.range (fun n ↦ e0 (a0 n)))).symm
      _ = K.embedding le_top (e0 (⨆ n, a0 n)) := by rw [e0.map_iSup]
      _ = ⊤ := by rw [ha0, map_top, map_top]
  · intro n
    exact (DFunLike.congr_fun (hq le_top) (e0 (a0 n))).trans
      ((hqzero (a0 n)).trans (hq0 n))
  · intro b hb hqb
    have hKsize0 : Cardinal.mk K.initial.dense ≤ F.lam := by
      exact hinit.symm ▸ hsize0
    obtain ⟨_, happears⟩ := K.cardinal_mk_le_and_appears hKsize0
    obtain ⟨⟨β, x⟩, hxb⟩ := (K.newElements_final_bijective happears).surjective b
    let ξ := indexStageSubset F.lam (K.newElements β) (hsize β) x
    let γ := τ (β, ξ)
    let y : (K.stage (γ : InsertionChainIndex F)).Carrier :=
      K.embedding (WithTop.coe_le_coe.mpr (hτ β ξ)) x.val
    have hy : K.embedding le_top y = b := by
      change K.embedding le_top
        (K.embedding (WithTop.coe_le_coe.mpr (hτ β ξ)) x.val) = b
      rw [← BoundedLatticeHom.comp_apply, ← K.embedding_comp]
      exact hxb
    have hypos : ⊥ < y := by
      apply bot_lt_iff_ne_bot.mpr
      intro hz
      have hbzero : b = ⊥ := by rw [← hy, hz, map_bot]
      exact (ne_of_gt hb) hbzero
    have hyq : q (γ : InsertionChainIndex F) y = ⊥ := by
      rw [← DFunLike.congr_fun (hq le_top) y]
      change q ⊤ (K.embedding le_top y) = ⊥
      rw [hy, hqb]
    have hlocal : (K.successor γ).parameters.element = yᶜ := hrule β x hypos hyq
    refine ⟨γ, ?_⟩
    rw [hlocal, map_compl', compl_compl, hy]

end Paper
