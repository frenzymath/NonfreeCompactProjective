import Paper.BooleanAlgebra.WellOrderedRegularUnion
import Paper.BooleanAlgebra.DirectedRegularCone
import Paper.BooleanAlgebra.CCCEmbedding

/-!
# The ccc property for continuous diagrams with varying Boolean carriers

Source: Lemma 7.10 and its use in the limit construction, pp. 48--49 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v w

namespace Paper.BooleanAlgebra

/-- A continuous well-ordered diagram of regular ccc Boolean embeddings has a ccc union,
even when its stages have different carriers.

Source: Lemma 7.10 and the direct-limit construction on pp. 48--49 of
`literature/nonfree_tree_algebra_lecture.pdf`.
Replace each stage by the range of its cone map in the union. The inverse to the cone
map onto its range is a Boolean isomorphism, so the ranges are ccc. The directed-cone
regularity theorem makes each cone map regular; composing with this inverse makes each
range inclusion regular. Compatibility gives increasing ranges. At a nonzero limit,
the assumed factorization in the original diagram puts every range element in an
earlier range. Coverage is unchanged. The well-ordered regular union theorem gives ccc.
No completeness or size assumption, and no absence of a last index, is needed. -/
theorem isCCC_of_continuous_regular_diagram {I : Type u}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (A : I → Type v) [∀ i, BooleanAlgebra (A i)]
    {B : Type w} [BooleanAlgebra B]
    (f : ∀ i k, i ≤ k → BoundedLatticeHom (A i) (A k))
    (hf : ∀ i k h, IsRegularEmbedding (f i k h))
    (j : ∀ i, BoundedLatticeHom (A i) B)
    (hinj : ∀ i, Function.Injective (j i))
    (hj : ∀ i k h, (j k).comp (f i k h) = j i)
    (hccc : ∀ i, IsCCC (A i))
    (hcontinuous : ∀ i, Order.IsSuccLimit i →
      ∀ a : A i, ∃ k, ∃ h : k < i, ∃ b, f k i h.le b = a)
    (hcover : ∀ b : B, ∃ i a, j i a = b) : IsCCC B := by
  classical
  let R (i : I) : BooleanSubalgebra B :=
    { carrier := Set.range (j i)
      bot_mem' := ⟨⊥, map_bot (j i)⟩
      compl_mem' := by
        rintro x ⟨a, rfl⟩
        exact ⟨aᶜ, map_compl' (j i) a⟩
      supClosed' := by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        exact ⟨a ⊔ b, map_sup (j i) a b⟩
      infClosed' := by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        exact ⟨a ⊓ b, map_inf (j i) a b⟩ }
  let preimage (i : I) (x : R i) : A i := x.property.choose
  have hr (i : I) (x : R i) : j i (preimage i x) = x := x.property.choose_spec
  let r (i : I) : BoundedLatticeHom (R i) (A i) :=
    { toFun := preimage i
      map_bot' := hinj i (by rw [hr, map_bot]; rfl)
      map_top' := hinj i (by rw [hr, map_top]; rfl)
      map_sup' := fun x y ↦ hinj i (by rw [hr, map_sup, hr, hr]; rfl)
      map_inf' := fun x y ↦ hinj i (by rw [hr, map_inf, hr, hr]; rfl) }
  have hbij (i : I) : Function.Bijective (r i) := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact (hr i x).symm.trans ((congrArg (j i) hxy).trans (hr i y))
    · intro a
      refine ⟨⟨j i a, ⟨a, rfl⟩⟩, ?_⟩
      exact hinj i (hr i _)
  have hRmono : Monotone R := by
    intro i k h x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨f i k h a, DFunLike.congr_fun (hj i k h) a⟩
  apply isCCC_of_wellOrdered_regular_union R hRmono
  · intro i
    exact isCCC_of_injective_inf_bot (r i) (hbij i).1 (map_bot (r i))
      (map_inf (r i)) (hccc i)
  · intro i
    have heq : (j i).comp (r i) = (R i).subtype := by
      ext x
      exact hr i x
    rw [← heq]
    exact (regularEmbedding_of_directed_cone A f hf j hinj hj hcover i).comp
      (regularEmbedding_of_bijective (r i) (hbij i))
  · intro i hi x hx
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨k, hki, b, rfl⟩ := hcontinuous i hi a
    exact ⟨k, hki, ⟨b, (DFunLike.congr_fun (hj k i hki.le) b).symm⟩⟩
  · intro b
    obtain ⟨i, a, rfl⟩ := hcover b
    exact ⟨i, a, rfl⟩

end Paper.BooleanAlgebra
