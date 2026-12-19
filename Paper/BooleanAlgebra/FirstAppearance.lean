import Paper.BooleanAlgebra.StageIndexing

/-!
# Unique first appearances in an insertion chain

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the scheduling paragraph before
Definition 8.7, p. 60. This expands the identification of elements with their first appearances.
-/

universe u

namespace Paper.InsertionChain

/-- If every final element appears at a proper stage, the final embeddings give a bijection
from the disjoint union of the first-appearance subsets onto the final carrier.

Source: the scheduling paragraph before Definition 8.7, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Equal final images of new elements at unequal stages would put the later element in
the earlier-stage image, by composition and injectivity of the final embedding. Their stages
therefore agree, and injectivity also identifies their preimages. For surjectivity choose the
least proper stage representing a final element. Its preimage is new, since any earlier
representation inside that stage would give an earlier final representation.
-/
theorem newElements_final_bijective {F : TestFamily.{u}} (K : InsertionChain F)
    (happears : ∀ x : (K.stage ⊤).Carrier, ∃ β : F.Index,
      ∃ y : (K.stage (β : InsertionChainIndex F)).Carrier, K.embedding le_top y = x) :
    Function.Bijective (fun p : (β : F.Index) × K.newElements β ↦
      K.embedding le_top p.2.val) := by
  classical
  have distinct {β γ : F.Index} (b : K.newElements β) (c : K.newElements γ)
      (hβγ : β < γ) (heq : K.embedding le_top b.val = K.embedding le_top c.val) :
      False := by
    have h : (β : InsertionChainIndex F) < (γ : InsertionChainIndex F) := by
      exact_mod_cast hβγ
    apply c.property.2
    refine Set.mem_iUnion.mpr ⟨(β : InsertionChainIndex F),
      Set.mem_iUnion.mpr ⟨h, ?_⟩⟩
    refine ⟨b.val, K.embedding_injective le_top ?_⟩
    calc
      K.embedding le_top (K.embedding h.le b.val) = K.embedding le_top b.val := by
        exact (congrArg (fun f ↦ f b.val) (K.embedding_comp h.le le_top)).symm
      _ = K.embedding le_top c.val := heq
  constructor
  · rintro ⟨β, b⟩ ⟨γ, c⟩ heq
    have hβγ : β = γ := by
      rcases lt_trichotomy β γ with h | h | h
      · exact False.elim (distinct b c h heq)
      · exact h
      · exact False.elim (distinct c b h heq.symm)
    subst γ
    have hbc : b = c := Subtype.ext (K.embedding_injective le_top heq)
    subst c
    rfl
  · intro x
    let S : Set F.Index := {β | ∃ y : (K.stage (β : InsertionChainIndex F)).Carrier,
      K.embedding le_top y = x}
    have hS : S.Nonempty := happears x
    let β : F.Index := wellFounded_lt.min S hS
    obtain ⟨y, hy⟩ := wellFounded_lt.min_mem S hS
    have hnew : y ∈ K.newElements β := by
      refine ⟨Set.mem_univ y, ?_⟩
      intro h
      obtain ⟨α, h⟩ := Set.mem_iUnion.mp h
      obtain ⟨hα, z, hz⟩ := Set.mem_iUnion.mp h
      obtain ⟨γ, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hα)
      have hγ : γ < β := by exact_mod_cast hα
      have hrep : γ ∈ S := by
        refine ⟨z, ?_⟩
        calc
          K.embedding le_top z = K.embedding le_top (K.embedding hα.le z) :=
            congrArg (fun f ↦ f z) (K.embedding_comp hα.le le_top)
          _ = x := by rw [hz, hy]
      exact wellFounded_lt.not_lt_min S hrep hγ
    exact ⟨⟨β, ⟨y, hnew⟩⟩, hy⟩

end Paper.InsertionChain
