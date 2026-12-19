import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLatticeIntervals
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.CompletionTheorem
import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.OrderDensity

/-!
# Completion and old intervals

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Proposition 6.5,
pp. 36--37 of `literature/nonfree_tree_algebra_lecture.pdf`.

Passing to the interval below an element of the old Boolean algebra commutes with
passing to its completion.
-/

universe u v w

namespace Paper

/-- A lower interval of a complete Boolean algebra is complete with the relative Boolean
operations. Source: Definition 2.7 and the interval paragraph of Proposition 6.5,
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 5 and 36--37. -/
instance booleanIntervalCompleteBooleanAlgebra {B : Type u} [CompleteBooleanAlgebra B]
    (b : B) : CompleteBooleanAlgebra (BooleanInterval b) where
  __ := Set.Iic.instCompleteLattice
  __ := booleanIntervalBooleanAlgebra b

/-- The embedding of the old interval into the corresponding interval in a completion.

Source: Proposition 6.5, interval paragraph in the uniqueness proof, pp. 36--37 of
`literature/nonfree_tree_algebra_lecture.pdf`. -/
def booleanIntervalEmbedding {A : Type u} [BooleanAlgebra A]
    (C : BooleanCompletionData.{u, v} A) (b : A) :
    BooleanInterval b → BooleanInterval (C.embedding b) :=
  fun a => ⟨C.embedding a, (OrderHomClass.monotone C.embedding) a.property⟩

/-- The same restricted embedding, bundled as a bounded lattice homomorphism. -/
def booleanIntervalEmbeddingHom {A : Type u} [BooleanAlgebra A]
    (C : BooleanCompletionData.{u, v} A) (b : A) :
    BoundedLatticeHom (BooleanInterval b) (BooleanInterval (C.embedding b)) where
  toFun := booleanIntervalEmbedding C b
  map_sup' := by
    intro a a'
    apply Subtype.ext
    change C.embedding ((a : A) ⊔ (a' : A)) = C.embedding a ⊔ C.embedding a'
    exact map_sup C.embedding _ _
  map_inf' := by
    intro a a'
    apply Subtype.ext
    change C.embedding ((a : A) ⊓ (a' : A)) = C.embedding a ⊓ C.embedding a'
    exact map_inf C.embedding _ _
  map_top' := by
    apply Subtype.ext
    change C.embedding b = C.embedding b
    rfl
  map_bot' := by
    apply Subtype.ext
    change C.embedding (⊥ : A) = (⊥ : C.Carrier)
    exact map_bot C.embedding

/-- Restricting a completion to the interval below an old element gives a completion of
the restricted old algebra, and this completion is unique over that interval algebra.

Source: Proposition 6.5, final paragraphs of the uniqueness proof, §6.1, pp. 36--37 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The complete Boolean algebra on `BooleanInterval (C.embedding b)` is the inherited relative
Boolean algebra from Definition 2.7. The first two conjuncts give injectivity and order density
of the restricted embedding, so together with that inherited complete structure they say exactly
that the interval is a completion. The final conjunct identifies it uniquely with every chosen
completion of `BooleanInterval b` over the restricted embedding. The proof is the paper's
interval argument: an element below `C.embedding b` is bounded below by a positive old element
from density, and uniqueness follows from `booleanCompletion_exists_unique` applied to the
restricted dense embedding. -/
theorem booleanCompletion_interval
    (A : Type u) [BooleanAlgebra A]
    (C : BooleanCompletionData.{u, v} A) (b : A) :
    Function.Injective (booleanIntervalEmbeddingHom C b) ∧
      IsOrderDense (Set.range (booleanIntervalEmbeddingHom C b)) ∧
      ∀ (D : BooleanCompletionData.{u, w} (BooleanInterval b)),
        ∃! e : BooleanInterval (C.embedding b) ≃o D.Carrier,
          ∀ a : BooleanInterval b,
            e (booleanIntervalEmbeddingHom C b a) = D.embedding a := by
  have hInjective : Function.Injective (booleanIntervalEmbeddingHom C b) := by
    intro a a' h
    apply Subtype.ext
    apply C.embedding_injective
    exact congrArg (fun x : BooleanInterval (C.embedding b) => (x : C.Carrier)) h
  have hDense : IsOrderDense (Set.range (booleanIntervalEmbeddingHom C b)) := by
    intro x hx
    change (⊥ : C.Carrier) < (x : C.Carrier) at hx
    rcases C.orderDense (x : C.Carrier) hx with ⟨y, ⟨a, rfl⟩, ha_pos, ha_le⟩
    have ha_le_b_map : C.embedding a ≤ C.embedding b := ha_le.trans x.property
    have ha_inf_b : a ⊓ b = a := by
      apply C.embedding_injective
      rw [map_inf]
      exact inf_eq_left.mpr ha_le_b_map
    have ha_le_b : a ≤ b := by
      rw [← ha_inf_b]
      exact inf_le_right
    let a' : BooleanInterval b := ⟨a, ha_le_b⟩
    refine ⟨booleanIntervalEmbeddingHom C b a', ⟨a', rfl⟩, ?_, ?_⟩
    · change (⊥ : C.Carrier) < C.embedding a
      exact ha_pos
    · change C.embedding a ≤ (x : C.Carrier)
      exact ha_le
  refine ⟨hInjective, hDense, ?_⟩
  intro D
  let Cb : BooleanCompletionData.{u, v} (BooleanInterval b) :=
    { Carrier := BooleanInterval (C.embedding b)
      completeBooleanAlgebra := inferInstance
      embedding := booleanIntervalEmbeddingHom C b
      embedding_injective := hInjective
      orderDense := hDense }
  obtain ⟨e, he, huniq⟩ :=
    (booleanCompletion_exists_unique (BooleanInterval b)).2 Cb D
  refine ⟨e, ?_, ?_⟩
  · exact he
  · intro e' he'
    exact huniq e' he'

end Paper
