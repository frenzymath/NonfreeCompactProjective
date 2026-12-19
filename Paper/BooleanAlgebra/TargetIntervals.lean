import Paper.BooleanAlgebra.CountableCoproductFreeFactor
import Paper.BooleanAlgebra.IntervalEmbeddingExtension
import Paper.BooleanAlgebra.Target

/-!
# Test algebras in every positive target interval

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 8.4 and its proof, p. 59.

The target may be any choice of the coproduct and completion in Definition 8.3, with
independent carrier universes. The codomain is the relative Boolean algebra below the
prescribed positive element `x`, so the homomorphism sends the source unit to `x`.
No countable chain condition on the target or preservation of infinite joins is assumed.
-/

universe u v w

namespace Paper

/-- Every positive interval of the target contains a unital copy of every test algebra.

Source: Lemma 8.4 and its proof, p. 59 of
`literature/nonfree_tree_algebra_lecture.pdf`. The interval has relative unit `x` and
relative complement `a ↦ x ⊓ aᶜ`, as in Definition 2.7. Thus a bounded lattice homomorphism
into it is a Boolean homomorphism with unit exactly `x`; injectivity makes it an embedding.

Proof: By density of the specified completion embedding choose a positive `h` in the
coproduct `H` whose image lies below `x`. Identify `H` with this image only through the
injective completion embedding. The factors `G_delta` are nontrivial by the rectangle
test applied to their nontrivial `E_delta` copies. Apply the rectangle test again in `H`
to obtain a nonzero rectangle `v ≤ h`, with positive entries `g_delta` from finitely many
distinct factors `G_delta`.

Fix `gamma`. If its factor is absent from this rectangle, choose any copy number `m`.
For positive `e` in that copy, its image in `G_gamma` is positive by the rectangle test,
so adjoining it as a new outer factor makes a positive rectangle below both `h` and the
image of `e`. If the factor is present, find a positive inner rectangle `r ≤ g_gamma`
in `G_gamma`. It involves only finitely many copy numbers. Choose `m` outside this set.
For every positive `e : E_gamma`, the inner rectangle `r ⊓ e^(m)` is positive. Replace
the `gamma` entry of the outer rectangle by this smaller inner rectangle. The outer
rectangle test makes the result positive, and it lies below both `h` and the image of
`e^(m)` in `H`. In both cases, meeting `h` with the image of any positive `e` from this
fixed spare copy is positive. Empty rectangles have value one, so these arguments also
cover constant expressions and the absence of any factor inputs.

The map `f(e) = h ⊓ e^(m)`, with all images taken in `Q`, is a Boolean homomorphism
from `E_gamma` into the interval below `h`: meeting with `h` preserves finite operations
and relative complement, and sends one to `h`. Its kernel is zero by the positivity
just proved. If `f(a) = f(b)`, preservation of Boolean operations sends the symmetric
difference of `a` and `b` to zero. A nonzero symmetric difference would contradict that
positivity, so `a = b`. Thus `f` is injective.

Since `E_gamma` is nontrivial, Lemma 2.13 applied to its unit supplies a homomorphism
`epsilon : E_gamma -> Bool`. Put `c = x ⊓ hᶜ`. Then `h` and `c` are disjoint and
`h ⊔ c = x`. The map from `Bool` into the interval below `c` sending false to zero
and true to `c` is a Boolean homomorphism, including when `c = 0`. Compose it with
`epsilon` and pair it with `f`. The interval decomposition over the disjoint pieces
`h, c` identifies this pair with the homomorphism
`e ↦ f(e) ⊔ (if epsilon(e) then c else 0)` into the interval below `x`.
It sends one to `h ⊔ c = x`. Equality of two images implies equality after meeting
with `h`, where the resulting images are those of `f`; injectivity of `f` gives equality
of the source elements. This is the required unital Boolean embedding.
-/
theorem TargetData.exists_testAlgebra_embedding_interval {F : TestFamily.{u}}
    (T : TargetData.{u, v, w} F) (γ : F.Index) (x : T.Q) (hx : ⊥ < x) :
    ∃ f : BoundedLatticeHom (F.E γ) (BooleanInterval x), Function.Injective f := by
  classical
  let _ : ∀ δ, Nontrivial (F.G δ) := fun δ ↦
    Function.Injective.nontrivial
      ((rectangleTest (F.factor δ).inclusion (F.factor δ).isCoproduct).2.1 0)
  obtain ⟨y, ⟨h, rfl⟩, hy, hyx⟩ := T.completion.orderDense x hx
  have hh : h ≠ ⊥ := by
    intro heq
    exact hy.ne' (by rw [heq, map_bot])
  obtain ⟨s, b, hb, hbh⟩ :=
    (rectangleTest T.coproduct.inclusion T.coproduct.isCoproduct).2.2 h hh
  have hbpos := ((rectangleTest T.coproduct.inclusion
    T.coproduct.isCoproduct).1 s b).1 hb
  let a : F.G γ := if hγ : γ ∈ s then b ⟨γ, hγ⟩ else ⊤
  have ha : a ≠ ⊥ := by
    dsimp [a]
    split_ifs with hγ
    · exact hbpos _
    · exact top_ne_bot
  obtain ⟨m, hm⟩ := countableCoproduct_exists_free_factor
    (F.factor γ).inclusion (F.factor γ).isCoproduct a ha
  have hpositive : ∀ e : F.E γ, e ≠ ⊥ →
      h ⊓ T.coproduct.inclusion γ (F.copyInclusion γ m e) ≠ ⊥ := by
    intro e he
    have hinner := hm e he
    have hcopy : F.copyInclusion γ m e ≠ ⊥ := by
      intro hz
      exact hinner (by change a ⊓ F.copyInclusion γ m e = ⊥; rw [hz, inf_bot_eq])
    have hrect := booleanRectangle_inf_factor_ne_bot T.coproduct.inclusion
      T.coproduct.isCoproduct s b hbpos γ (F.copyInclusion γ m e) hcopy
      (fun hγ ↦ by simpa [a, hγ, TestFamily.copyInclusion] using hinner)
    intro heq
    exact hrect (le_bot_iff.mp (heq ▸ inf_le_inf_right _ hbh))
  apply exists_embedding_interval_of_nonzero_meets (T.copyToQ γ m)
    (T.embedding h) x hyx
  intro e he hzero
  apply hpositive e he
  have hz : T.embedding (h ⊓ T.coproduct.inclusion γ (F.copyInclusion γ m e)) =
      T.embedding ⊥ := by
    rw [map_inf, map_bot]
    exact hzero
  exact T.completion.embedding_injective hz

end Paper
