import Mathlib.Data.Finset.Lattice.Fold
import Paper.BooleanAlgebra.Coproduct
import Paper.BooleanAlgebra.FiniteExpansion
import Paper.BooleanAlgebra.PointRectangle
import Paper.BooleanAlgebra.TwoValuedPoints

/-!
# The rectangle test for Boolean coproducts

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph defining rectangles
and Lemma 2.17, pp. 8–9.

A rectangle has a finite support of factor indices and one entry from each supported
factor. Its value is the finite meet of the canonical images. Indexing the entries by the
support subtype enforces distinct factor indices and imposes no condition on factors
outside that support. The empty support gives the unit.
-/

universe u v w

namespace Paper

/-- The rectangle with support `F` and factor entries `b`, as defined immediately before
Lemma 2.17, p. 8 of `literature/nonfree_tree_algebra_lecture.pdf`.

Only finite meets are used. The support is a finset, so a factor occurs at most once, and
the entries are specified only at factors in the support. For `F = ∅` this is `⊤`.
No injectivity or nontriviality assumption is needed to define a rectangle.
-/
def booleanRectangle {ι : Type u} {B : ι → Type v} [∀ i, BooleanAlgebra (B i)]
    {H : Type w} [BooleanAlgebra H] (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (F : Finset ι) (b : ∀ i : F, B i.1) : H :=
  F.attach.inf fun i ↦ inclusion i.1 (b i)

/-- Lemma 2.17 (Rectangle test), pp. 8–9 of
`literature/nonfree_tree_algebra_lecture.pdf`.

For a coproduct of nontrivial factors, a rectangle is nonzero exactly when all its entries
are nonzero. Every canonical factor homomorphism is injective, and every nonzero element
of the coproduct lies above a nonzero rectangle. No nonempty-support hypothesis is imposed,
and the entire factor index type may be empty. Nontriviality is required of every factor,
including factors outside the support; nontriviality of `H` is a consequence, not a hypothesis.

Proof: Fix `F` and entries `b` that are all nonzero. For each `i ∈ F`, use Lemma 2.13
to choose a Boolean homomorphism from `B i` to `Bool` taking its specified entry to `true`.
For every other factor, apply the same lemma to its nonzero unit to choose a homomorphism
to `Bool`. Choice selects these maps simultaneously for all indices. Lift their codomain
to `ULift.{w} Bool`, which lies in the universe of `H` and has the same two-element Boolean
operations. The universal property `hcoproduct.universal` extends this family to a Boolean
homomorphism from `H`. It sends the rectangle to the unit, because homomorphisms preserve
finite meets and all supported entries have image one. It sends bottom to bottom, so the
rectangle cannot be bottom. This argument includes the empty rectangle and the empty family
of factors. Conversely, a zero entry has zero canonical image, and the rectangle is below
that image by the finite-meet bound. It is therefore zero. This proves the first conjunct.

For injectivity, suppose `a ≠ b` in a fixed factor. Their Boolean symmetric difference
`(a ⊓ bᶜ) ⊔ (b ⊓ aᶜ)` is nonzero: if both joinands vanished, the Boolean decompositions
of `a` and `b` along the other element would give both `a ≤ b` and `b ≤ a`. The singleton
rectangle criterion says that the image of this difference is nonzero. Equal images of
`a` and `b` would make its image zero, because the canonical map preserves meet, join, and
complement. This contradiction proves injectivity, the second conjunct.

Finally, the values of finite Boolean terms in tagged factor elements contain every factor
image and bottom and are closed under complement, meet, and join. Apply
`hcoproduct.generates` to this set to see that every element of `H` is such a term value.
For a nonzero value `x`, collect the finitely many tagged elements appearing in a term
representing it into a finite list, allowing repetitions. Lemma 2.10 expands the term value
as the finite join of its selected signed cells. At least one cell is nonzero, since a
finite join of zero elements is zero, and that cell is below `x`.

Let `F` be the finite set of factor indices in that cell. For each `i ∈ F`, meet inside
`B i` all the entries appearing with factor index `i`, complementing those whose cell sign
is negative. Call the resulting entry `b i`. Preservation of complements and finite meets,
together with associativity and commutativity, identifies the chosen cell with
`booleanRectangle inclusion F b`. It is nonzero and below `x`, proving the last conjunct.
If the representing term has no inputs, the nonzero cell and its rectangle are both the
empty meet, so the same argument still applies.
-/
theorem rectangleTest {ι : Type u} {B : ι → Type v} [∀ i, BooleanAlgebra (B i)]
    [∀ i, Nontrivial (B i)] {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hcoproduct : IsBooleanCoproduct B inclusion) :
    (∀ (F : Finset ι) (b : ∀ i : F, B i.1),
      booleanRectangle inclusion F b ≠ ⊥ ↔ ∀ i : F, b i ≠ ⊥) ∧
    (∀ i, Function.Injective (inclusion i)) ∧
    (∀ x : H, x ≠ ⊥ →
      ∃ (F : Finset ι) (b : ∀ i : F, B i.1),
        booleanRectangle inclusion F b ≠ ⊥ ∧ booleanRectangle inclusion F b ≤ x) := by
  classical
  -- The powerset of a lifted singleton is a two-element algebra in universe w.
  let C := Set (ULift.{w} Unit)
  let lift : BoundedLatticeHom Bool C :=
    { toFun := fun b ↦ if b then ⊤ else ⊥
      map_sup' := by intro a b; cases a <;> cases b <;> simp
      map_inf' := by intro a b; cases a <;> cases b <;> simp
      map_top' := rfl
      map_bot' := rfl }
  have criterion : ∀ (F : Finset ι) (b : ∀ i : F, B i.1),
      booleanRectangle inclusion F b ≠ ⊥ ↔ ∀ i : F, b i ≠ ⊥ := by
    intro F b
    constructor
    · intro hr i hi
      apply hr
      apply bot_unique
      exact (Finset.inf_le (Finset.mem_attach F i)).trans (by simp [hi])
    · intro hb
      have points : ∀ i, ∃ f : BoundedLatticeHom (B i) Bool,
          ∀ hi : i ∈ F, f (b ⟨i, hi⟩) = true := by
        intro i
        by_cases hi : i ∈ F
        · obtain ⟨f, hf⟩ := (twoValuedPoints (B i)).2.2 (b ⟨i, hi⟩) (hb ⟨i, hi⟩)
          exact ⟨f, fun _ ↦ hf⟩
        · obtain ⟨f, _⟩ := (twoValuedPoints (B i)).2.2 ⊤ top_ne_bot
          exact ⟨f, fun h ↦ (hi h).elim⟩
      choose f hf using points
      obtain ⟨g, hg, _⟩ := hcoproduct.universal (fun i ↦ lift.comp (f i))
      have hgi (i : ι) (a : B i) : g (inclusion i a) = lift (f i a) :=
        congrArg (fun k : BoundedLatticeHom (B i) C ↦ k a) (hg i)
      have htop : g (booleanRectangle inclusion F b) = ⊤ := by
        rw [booleanRectangle, map_finset_inf]
        apply top_unique
        apply Finset.le_inf
        intro i _
        rw [Function.comp_apply, hgi, hf i i.property]
        exact le_rfl
      intro hz
      rw [hz, map_bot] at htop
      exact bot_ne_top htop
  refine ⟨criterion, ?_, ?_⟩
  · have singleton (i : ι) (a : B i) : inclusion i a ≠ ⊥ ↔ a ≠ ⊥ := by
      let d : ∀ j, B j := Function.update (fun j ↦ (⊤ : B j)) i a
      have h := criterion {i} (fun j ↦ d j.1)
      have heq : booleanRectangle inclusion {i} (fun j ↦ d j.1) = inclusion i a := by
        unfold booleanRectangle
        rw [Finset.inf_attach {i} (fun j ↦ inclusion j (d j))]
        simp [d]
      rw [heq] at h
      refine h.trans ⟨fun ha ↦ ?_, fun ha j ↦ ?_⟩
      · simpa [d] using ha ⟨i, Finset.mem_singleton_self i⟩
      · rcases j with ⟨j, hj⟩
        have heq : j = i := Finset.mem_singleton.mp hj
        subst j
        simpa [d] using ha
    intro i a b hab
    by_contra hne
    have hd : symmDiff a b ≠ ⊥ := fun h ↦ hne (symmDiff_eq_bot.mp h)
    apply ((singleton i _).mpr hd)
    rw [map_symmDiff', hab, symmDiff_self]
  · intro x hx
    -- Pointwise generation supplies the cell witness without a term expansion.
    obtain ⟨f, hf⟩ := (twoValuedPoints H).2.2 x hx
    obtain ⟨F, b, hr, hle⟩ :=
      existsPointFactorMeet inclusion hcoproduct.generates f x hf
    refine ⟨F, fun i ↦ b i.1, ?_, ?_⟩
    · rw [booleanRectangle, Finset.inf_attach F (fun i ↦ inclusion i (b i))]
      intro heq
      rw [heq, map_bot] at hr
      cases hr
    · simpa only [booleanRectangle,
        Finset.inf_attach F (fun i ↦ inclusion i (b i))] using hle

end Paper
