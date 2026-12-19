import Mathlib.Order.BooleanSubalgebra
import Paper.BooleanAlgebra.Presentation
import Paper.BooleanAlgebra.PresentationExistence

/-!
# Coproducts of Boolean algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.16 and the
universal-property sentence immediately following it, p. 8.

The symbols are the tagged elements `Σ i, B i`, so elements belonging to distinct factors
remain distinct symbols. The five relation families below prescribe exactly the Boolean
operations within each factor. The canonical maps are bounded lattice homomorphisms;
these automatically preserve complements by `map_compl'`.

The index type may be empty and factors may be trivial. Injectivity of the canonical maps
requires the separate nontriviality hypotheses of Lemma 2.17 and is not part of this definition.
As in `BooleanPresentation`, the universal property ranges over target algebras in the
universe of the coproduct carrier. The existence theorem uses the universe of the tagged
symbol type, with no cardinality, finiteness, or nontriviality hypothesis.
-/

universe u v w

namespace Paper

/-- The five families of equations in Definition 2.16, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The equations identify the symbols for bottom, top, complement, meet, and join with the
corresponding operations. There are no additional relations between different factors.
-/
def booleanCoproductRelations {ι : Type u} (B : ι → Type v)
    [∀ i, BooleanAlgebra (B i)] : Set (BooleanEquation (Sigma B)) :=
  {e | (∃ i, e = ⟨.symbol ⟨i, ⊥⟩, .bot⟩) ∨
    (∃ i, e = ⟨.symbol ⟨i, ⊤⟩, .top⟩) ∨
    (∃ i, ∃ b : B i, e = ⟨.symbol ⟨i, bᶜ⟩, .compl (.symbol ⟨i, b⟩)⟩) ∨
    (∃ i, ∃ b c : B i,
      e = ⟨.symbol ⟨i, b ⊓ c⟩, .inf (.symbol ⟨i, b⟩) (.symbol ⟨i, c⟩)⟩) ∨
    (∃ i, ∃ b c : B i,
      e = ⟨.symbol ⟨i, b ⊔ c⟩, .sup (.symbol ⟨i, b⟩) (.symbol ⟨i, c⟩)⟩)}

/-- Generation and the universal property of the canonical maps of a Boolean coproduct.

Source: Definition 2.16 and its following sentence, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`. Generation means generation as a Boolean
subalgebra under finite operations, using `IsBooleanGenerating` from Definition 2.15.
The factorization equation is equality of bounded lattice homomorphisms, so uniqueness
specifies the whole homomorphism, not merely its values on a selected generating set.
-/
structure IsBooleanCoproduct {ι : Type u} (B : ι → Type v)
    [∀ i, BooleanAlgebra (B i)] {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H) : Prop where
  /-- The union of the factor images generates the coproduct, as in Definition 2.16. -/
  generates : IsBooleanGenerating (fun p : Sigma B ↦ inclusion p.1 p.2)
  /-- A family of factor homomorphisms extends uniquely, as in Definition 2.16. -/
  universal : ∀ {C : Type w} [BooleanAlgebra C]
    (f : ∀ i, BoundedLatticeHom (B i) C),
    ∃! g : BoundedLatticeHom H C, ∀ i, g.comp (inclusion i) = f i

/-- A coproduct together with its canonical maps and its precise presentation.

Source: Definition 2.16, p. 8 of `literature/nonfree_tree_algebra_lecture.pdf`.
The presentation has exactly the displayed relations, and its generator at `(i, b)` is
the image of `b` under the canonical map from factor `i`. Retaining the presentation
records the source's definition as well as the resulting universal property.
-/
structure BooleanCoproductData {ι : Type u} (B : ι → Type v)
    [∀ i, BooleanAlgebra (B i)] where
  /-- The carrier of the coproduct in Definition 2.16. -/
  Carrier : Type w
  /-- The Boolean algebra structure of the coproduct in Definition 2.16. -/
  [booleanAlgebra : BooleanAlgebra Carrier]
  /-- The canonical homomorphism from each factor, in Definition 2.16. -/
  inclusion : ∀ i, BoundedLatticeHom (B i) Carrier
  /-- Generation and the factorization property following Definition 2.16. -/
  isCoproduct : IsBooleanCoproduct B inclusion
  /-- The presentation by tagged factor elements in Definition 2.16. -/
  presentation : BooleanPresentation (Sigma B) Carrier
  /-- There are exactly the five relation families displayed in Definition 2.16. -/
  presentation_relations : presentation.relations = booleanCoproductRelations B
  /-- Each tagged presentation generator is its canonical factor image. -/
  presentation_generator : ∀ i (b : B i), presentation.generator ⟨i, b⟩ = inclusion i b

attribute [instance] BooleanCoproductData.booleanAlgebra

/-- Existence of the coproduct with the presentation and universal property of
Definition 2.16, p. 8 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Apply existence of Boolean presentations (the construction after Definition 2.15)
to the symbol type `Σ i, B i` and `booleanCoproductRelations B`. This produces an algebra
`H` in the universe of that symbol type and a presentation `p` with precisely those relations.
For each `i`, send `b` to `p.generator ⟨i, b⟩`. The bottom and top equations give preservation
of the constants. The meet and join equations give preservation of the two binary operations,
so this function is a bounded lattice homomorphism `inclusion i`; the complement equations
also give complement preservation explicitly. The presentation generators generate `H`,
which is exactly generation by the union of these factor images.

Given homomorphisms `f i : B i → C`, assign the symbol `(i, b)` the value `f i b`.
Each of the five relation families holds because the corresponding `f i` preserves bottom,
top, complement, meet, and join; complement preservation is automatic for a bounded lattice
homomorphism between Boolean algebras. The presentation extension is therefore a homomorphism
`g : H → C` with `g (inclusion i b) = f i b` for all `i, b`. Extensionality gives the required
equalities of composites. Any other homomorphism with these composites agrees on every
presentation generator, hence equals `g` by uniqueness in the presentation. These data fill
all the fields of `BooleanCoproductData`.

The argument also applies to the empty index type, whose presentation is the initial
two-element Boolean algebra. If a factor is trivial, its bottom and top equations force
`H` to be trivial; a family of unital maps into `C` then forces `C` to be trivial as well.
Thus no nontriviality or nonempty-index assumption is necessary.
-/
theorem booleanCoproduct_nonempty {ι : Type u} (B : ι → Type v)
    [∀ i, BooleanAlgebra (B i)] :
    Nonempty (BooleanCoproductData.{u, v, max u v} B) := by
  obtain ⟨p⟩ := booleanPresentation_nonempty (booleanCoproductRelations B)
  let H := p.Carrier
  let gen : Sigma B → H := fun q => p.presentation.generator q
  have hbot : ∀ i, gen ⟨i, (⊥ : B i)⟩ = ⊥ := by
    intro i
    have h := p.presentation.generator_satisfies
      ⟨.symbol ⟨i, (⊥ : B i)⟩, .bot⟩
      (by
        rw [p.presentation_relations]
        exact Or.inl ⟨i, rfl⟩)
    simpa [gen, BooleanEquation.Satisfies, BooleanTerm.eval] using h
  have htop : ∀ i, gen ⟨i, (⊤ : B i)⟩ = ⊤ := by
    intro i
    have h := p.presentation.generator_satisfies
      ⟨.symbol ⟨i, (⊤ : B i)⟩, .top⟩
      (by
        rw [p.presentation_relations]
        exact Or.inr (Or.inl ⟨i, rfl⟩))
    simpa [gen, BooleanEquation.Satisfies, BooleanTerm.eval] using h
  have hinf : ∀ i (b c : B i), gen ⟨i, b ⊓ c⟩ = gen ⟨i, b⟩ ⊓ gen ⟨i, c⟩ := by
    intro i b c
    have h := p.presentation.generator_satisfies
      ⟨.symbol ⟨i, b ⊓ c⟩, .inf (.symbol ⟨i, b⟩) (.symbol ⟨i, c⟩)⟩
      (by
        rw [p.presentation_relations]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, c, rfl⟩))))
    simpa [gen, BooleanEquation.Satisfies, BooleanTerm.eval] using h
  have hsup : ∀ i (b c : B i), gen ⟨i, b ⊔ c⟩ = gen ⟨i, b⟩ ⊔ gen ⟨i, c⟩ := by
    intro i b c
    have h := p.presentation.generator_satisfies
      ⟨.symbol ⟨i, b ⊔ c⟩, .sup (.symbol ⟨i, b⟩) (.symbol ⟨i, c⟩)⟩
      (by
        rw [p.presentation_relations]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, b, c, rfl⟩))))
    simpa [gen, BooleanEquation.Satisfies, BooleanTerm.eval] using h
  let inclusion : ∀ i, BoundedLatticeHom (B i) H := fun i =>
    { toFun := fun b => gen ⟨i, b⟩
      map_sup' := fun b c => hsup i b c
      map_inf' := fun b c => hinf i b c
      map_top' := htop i
      map_bot' := hbot i }
  let R := booleanCoproductRelations B
  have hgen : IsBooleanGenerating (fun q : Sigma B => inclusion q.1 q.2) := by
    simpa [inclusion, gen] using p.presentation.generates
  have huniv : ∀ {C : Type (max u v)} [BooleanAlgebra C]
      (f : ∀ i, BoundedLatticeHom (B i) C),
      ∃! g : BoundedLatticeHom H C, ∀ i, g.comp (inclusion i) = f i := by
    intro C _ f
    let d : Sigma B → C := fun q => f q.1 q.2
    have hd : ∀ e ∈ R, e.Satisfies d := by
      intro e he
      change (∃ i, e = ⟨.symbol ⟨i, ⊥⟩, .bot⟩) ∨
        (∃ i, e = ⟨.symbol ⟨i, ⊤⟩, .top⟩) ∨
        (∃ i, ∃ b : B i, e = ⟨.symbol ⟨i, bᶜ⟩, .compl (.symbol ⟨i, b⟩)⟩) ∨
        (∃ i, ∃ b c : B i,
          e = ⟨.symbol ⟨i, b ⊓ c⟩, .inf (.symbol ⟨i, b⟩) (.symbol ⟨i, c⟩)⟩) ∨
        (∃ i, ∃ b c : B i,
          e = ⟨.symbol ⟨i, b ⊔ c⟩, .sup (.symbol ⟨i, b⟩) (.symbol ⟨i, c⟩)⟩) at he
      rcases he with h | h | h | h | h
      · rcases h with ⟨i, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
      · rcases h with ⟨i, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
      · rcases h with ⟨i, b, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, map_compl']
      · rcases h with ⟨i, b, c, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
      · rcases h with ⟨i, b, c, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
    have hdp : ∀ e ∈ p.presentation.relations, e.Satisfies d := by
      rw [p.presentation_relations]
      exact hd
    let g : BoundedLatticeHom H C := p.presentation.extend d hdp
    have hg : ∀ i, g.comp (inclusion i) = f i := by
      intro i
      apply BoundedLatticeHom.ext
      intro b
      simpa [g, inclusion, gen, d] using
        p.presentation.extend_generator d hdp ⟨i, b⟩
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    apply p.presentation.extend_unique d hdp g'
    intro q
    rcases q with ⟨i, b⟩
    have h := congrArg (fun k : BoundedLatticeHom (B i) C => k b) (hg' i)
    simpa [inclusion, gen, d] using h
  refine ⟨{
    Carrier := H
    booleanAlgebra := inferInstance
    inclusion := inclusion
    isCoproduct := {
      generates := hgen
      universal := huniv }
    presentation := p.presentation
    presentation_relations := p.presentation_relations
    presentation_generator := by
      intro i b
      rfl }⟩

/-- A chosen coproduct, with all its data supplied by `booleanCoproduct_nonempty`.

Source: Definition 2.16, p. 8 of `literature/nonfree_tree_algebra_lecture.pdf`.
The existence theorem supplies all algebraic data; this definition only selects the
resulting witness by classical choice.
-/
noncomputable def booleanCoproduct {ι : Type u} (B : ι → Type v)
    [∀ i, BooleanAlgebra (B i)] : BooleanCoproductData.{u, v, max u v} B :=
  Classical.choice (booleanCoproduct_nonempty B)

end Paper
