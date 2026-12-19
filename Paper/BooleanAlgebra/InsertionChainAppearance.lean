import Paper.BooleanAlgebra.InsertionChainMapJoins
import Paper.BooleanAlgebra.CountableDenseJoins

universe u

namespace Paper.InsertionChain

/-- Every element of the final complete stage appears at a proper stage.

Source: the appearance part of Lemma 8.6, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. Represent the element as a
countable join from the final dense algebra. The final index is a nonzero
limit, so each dense term has a representative at an earlier stage. Regularity
and uncountability bound these countably many indices by one proper index.
Transport all representatives there, take their join, and use arbitrary-join
preservation and compatibility of the stage maps to recover the original element.
Zero padding makes the argument apply to bottom and to trivial algebras as well.
-/
theorem appears_before_top {F : TestFamily.{u}} (K : InsertionChain F)
    (x : (K.stage ⊤).Carrier) :
    ∃ β : F.Index, ∃ y : (K.stage (β : InsertionChainIndex F)).Carrier,
      K.embedding le_top y = x := by
  classical
  let : Nonempty F.Index := ⟨InsertionChainIndex.zero F⟩
  let : NoMaxOrder F.Index := Cardinal.noMaxOrder F.uncountable.le
  have hlim : Order.IsSuccLimit (⊤ : InsertionChainIndex F) := WithTop.isSuccLimit_top
  obtain ⟨a, _, _, hax⟩ :=
    (BooleanAlgebra.exists_countable_disjoint_dense_join
      (K.stage_ccc ⊤) (K.stage ⊤).dense (K.stage_dense ⊤) x).2
  have ha : ∀ n : ℕ, ∃ β : F.Index,
      ∃ y : (K.stage (β : InsertionChainIndex F)).Carrier,
        K.embedding le_top y = (a n : (K.stage ⊤).Carrier) := by
    intro n
    obtain ⟨α, hα, y, _, hy⟩ := K.limit_union ⊤ hlim (a n) (a n).property
    obtain ⟨β, rfl⟩ := WithTop.ne_top_iff_exists.mp hα.ne
    exact ⟨β, y, hy⟩
  choose β y hy using ha
  obtain ⟨γ, hγ⟩ := InsertionChainIndex.exists_upper_bound F β
  let z : ℕ → (K.stage (γ : InsertionChainIndex F)).Carrier :=
    fun n ↦ K.embedding (WithTop.coe_le_coe.mpr (hγ n)) (y n)
  refine ⟨γ, ⨆ n, z n, ?_⟩
  have hmap : K.embedding le_top (⨆ n, z n) = ⨆ n, K.embedding le_top (z n) := by
    simpa only [← Set.range_comp, sSup_range, Function.comp_def] using K.embedding_map_sSup le_top (Set.range z)
  rw [hmap]
  calc
    (⨆ n, K.embedding le_top (z n)) = ⨆ n, (a n : (K.stage ⊤).Carrier) := by
      congr 1
      funext n
      dsimp only [z]
      rw [← BoundedLatticeHom.comp_apply, ← K.embedding_comp]
      exact hy n
    _ = x := hax

end Paper.InsertionChain
