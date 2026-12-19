import Paper.Codes.StageOrigin

/-!
# Least appearances of dense-stage elements

Source: Definition 7.6, pp. 46–49, and Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Dense transport is injective, since the ambient chain embedding is injective.
Source: Definition 7.6, pp. 46–49. -/
theorem InsertionChain.codeDenseMap_injective {F : TestFamily.{u}} (C : InsertionChain F)
    {α β : InsertionChainIndex F} (h : α ≤ β) : Function.Injective (C.codeDenseMap h) := by
  intro a b hab
  exact Subtype.ext (C.embedding_injective h (congrArg Subtype.val hab))

/-- A dense element first appears at the base or at a genuinely new successor input.
The bounds allow a restarted chain and a one-stage interval.
Source: Definition 7.11, pp. 49–50. -/
inductive StageCodeBirth {F : TestFamily.{u}} (C : InsertionChain F)
    (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
  | base (a : (C.stage ζ).dense)
  | successor (α : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
      (hαδ : InsertionChainIndex.succ F α ≤ δ)
      (a : (C.stage (InsertionChainIndex.succ F α)).dense)
      (hnew : ¬ ∃ b : (C.stage (α : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) b = a)

namespace StageCodeBirth

variable {F : TestFamily.{u}} {C : InsertionChain F} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}

/-- The birth stage. Source: Definition 7.11, pp. 49–50. -/
noncomputable def stage : StageCodeBirth C ζ δ hζδ → InsertionChainIndex F
  | .base _ => ζ
  | .successor α _ _ _ _ => InsertionChainIndex.succ F α

/-- The element transported to the final dense algebra.
Source: Definitions 7.6 and 7.11, pp. 46–50. -/
noncomputable def value : StageCodeBirth C ζ δ hζδ → (C.stage δ).dense
  | .base a => C.codeDenseMap hζδ a
  | .successor _ _ hαδ a _ => C.codeDenseMap hαδ a

/-- A proper index is strictly below its successor.
Source: the ordinal indexing of Definition 7.6, pp. 46–49. -/
theorem proper_lt_succ (α : F.Index) :
    (α : InsertionChainIndex F) < InsertionChainIndex.succ F α := by
  apply Order.lt_succ_of_not_isMax
  exact not_isMax_iff.mpr ⟨⊤, WithTop.coe_lt_top α⟩

/-- A birth stage is no later than any representative of the same final element.

Source: Definition 7.11, pp. 49–50.
Proof: the base stage is a lower bound by hypothesis. If a new successor element
had an earlier representative, that representative could be carried to the predecessor.
Composition and injectivity of the map from the successor to the final stage would
then put the new element in the old dense image, a contradiction.
-/
theorem stage_le (b : StageCodeBirth C ζ δ hζδ) (β : InsertionChainIndex F)
    (hζβ : ζ ≤ β) (hβδ : β ≤ δ) (a : (C.stage β).dense)
    (ha : C.codeDenseMap hβδ a = b.value) : b.stage ≤ β := by
  cases b with
  | base z => exact hζβ
  | successor α hζα hαδ z hnew =>
    change InsertionChainIndex.succ F α ≤ β
    by_contra h
    have hβα : β ≤ (α : InsertionChainIndex F) := Order.le_of_lt_succ (lt_of_not_ge h)
    apply hnew
    refine ⟨C.codeDenseMap hβα a, C.codeDenseMap_injective hαδ ?_⟩
    erw [C.codeDenseMap_comp, C.codeDenseMap_comp]
    exact ha

/-- Births are uniquely determined by their final values.

Source: Definition 7.11, pp. 49–50.
Proof: minimality makes their stages equal. A base and a new successor cannot have
the same stage. Equality of successor stages gives equality of the proper predecessor
indices; injectivity of the final embedding then identifies the representatives.
-/
theorem value_injective : Function.Injective (value (C := C) (hζδ := hζδ)) := by
  intro b c hbc
  have hstage : b.stage = c.stage := by
    cases c with
    | base a =>
      have hb := b.stage_le ζ le_rfl hζδ a hbc.symm
      cases b with
      | base _ => rfl
      | successor α hζα _ _ _ =>
        exact False.elim ((hζα.trans_lt (proper_lt_succ α)).not_ge hb)
    | successor β hζβ hβδ a hnew =>
      have hb := b.stage_le (InsertionChainIndex.succ F β)
        (hζβ.trans (Order.le_succ _)) hβδ a hbc.symm
      have hc := (StageCodeBirth.successor (hζδ := hζδ) β hζβ hβδ a hnew).stage_le b.stage
      cases b with
      | base z =>
        have hc' := hc le_rfl hζδ z hbc
        exact False.elim ((hζβ.trans_lt (proper_lt_succ β)).not_ge hc')
      | successor α hζα hαδ z hz =>
        exact le_antisymm hb (hc (hζα.trans (Order.le_succ _)) hαδ z hbc)
  cases b with
  | base a =>
    cases c with
    | base z =>
      congr 1
      exact C.codeDenseMap_injective hζδ hbc
    | successor β hζβ _ _ _ =>
      exact False.elim ((hζβ.trans_lt (proper_lt_succ β)).ne hstage)
  | successor α hζα hαδ a hnew =>
    cases c with
    | base z =>
      exact False.elim ((hζα.trans_lt (proper_lt_succ α)).ne' hstage)
    | successor β hζβ hβδ z hz =>
      have hab : α = β := WithTop.coe_injective
        ((Order.succ_eq_succ_iff_of_not_isMax
          (not_isMax_iff.mpr ⟨⊤, WithTop.coe_lt_top α⟩)
          (not_isMax_iff.mpr ⟨⊤, WithTop.coe_lt_top β⟩)).mp hstage)
      subst β
      have haz : a = z := C.codeDenseMap_injective hαδ hbc
      subst z
      rfl

/-- Every final dense element has a birth in the chosen interval.

Source: the retained-code recursion in Definition 7.11, pp. 49–50.
Proof: apply the chain's dense-origin dichotomy, whose interval induction uses the
dense union at limits. A base representative gives a base birth; a genuinely new successor
representative gives a successor birth. This also treats a final limit, a zero insertion,
and an arbitrary restart. The preceding minimality theorem makes this origin unique.
-/
theorem value_surjective : Function.Surjective (value (C := C) (hζδ := hζδ)) := by
  intro a
  rcases C.dense_origin ζ δ hζδ a with ⟨b, hb⟩ | ⟨α, hζα, hαδ, b, hnew, hb⟩
  · exact ⟨.base b, hb⟩
  · exact ⟨.successor α hζα hαδ b hnew, hb⟩

end StageCodeBirth
end Paper
