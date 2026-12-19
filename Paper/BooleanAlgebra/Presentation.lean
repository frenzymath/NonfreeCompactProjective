import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Hom.BoundedLattice

universe u v

namespace Paper

/-- Finite Boolean terms in the symbols `S`, used to write the prescribed equations
of Definition 2.15 (pp. 7–8). -/
inductive BooleanTerm (S : Type u) : Type u
  | symbol (s : S) : BooleanTerm S
  | bot : BooleanTerm S
  | top : BooleanTerm S
  | compl (t : BooleanTerm S) : BooleanTerm S
  | inf (t₁ t₂ : BooleanTerm S) : BooleanTerm S
  | sup (t₁ t₂ : BooleanTerm S) : BooleanTerm S

namespace BooleanTerm

/-- Evaluation of a finite Boolean term in a Boolean algebra under an assignment. -/
def eval {S : Type u} {D : Type v} [BooleanAlgebra D] :
    BooleanTerm S → (S → D) → D
  | .symbol s, d => d s
  | .bot, _ => ⊥
  | .top, _ => ⊤
  | .compl t, d => (eval t d)ᶜ
  | .inf t₁ t₂, d => eval t₁ d ⊓ eval t₂ d
  | .sup t₁ t₂, d => eval t₁ d ⊔ eval t₂ d

end BooleanTerm

/-- A prescribed Boolean equation between finite terms in the symbols `S`, as in
Definition 2.15 (pp. 7–8). -/
structure BooleanEquation (S : Type u) where
  lhs : BooleanTerm S
  rhs : BooleanTerm S

namespace BooleanEquation

/-- An assignment satisfies an equation when its two terms evaluate equally. -/
def Satisfies {S : Type u} {D : Type v} [BooleanAlgebra D]
    (e : BooleanEquation S) (d : S → D) : Prop :=
  e.lhs.eval d = e.rhs.eval d

end BooleanEquation

/-- A family of elements generates a Boolean algebra when every subset closed under
Boolean operations and containing the family is the whole algebra, the generation
condition used in Definition 2.15 (pp. 7–8). -/
def IsBooleanGenerating {S : Type u} {B : Type v} [BooleanAlgebra B]
    (x : S → B) : Prop :=
  ∀ (U : Set B),
    (∀ s, x s ∈ U) →
    (⊥ ∈ U) →
    (∀ {a}, a ∈ U → aᶜ ∈ U) →
    (∀ {a b}, a ∈ U → b ∈ U → a ⊓ b ∈ U) →
    (∀ {a b}, a ∈ U → b ∈ U → a ⊔ b ∈ U) →
    ∀ b, b ∈ U

/-- A Boolean presentation by generators and equations, as in Definition 2.15
(pp. 7–8).
The relations are finite Boolean equations in the symbols, while `extend` and
`extend_unique` express the universal property over Boolean algebras in the
universe of the presented algebra. -/
structure BooleanPresentation (S : Type u) (B : Type v) [BooleanAlgebra B] where
  /-- The distinguished generator associated to each symbol. -/
  generator : S → B
  /-- The prescribed Boolean equations. -/
  relations : Set (BooleanEquation S)
  /-- The distinguished generators satisfy every prescribed equation in `B`. -/
  generator_satisfies : ∀ e ∈ relations, e.Satisfies generator
  /-- The distinguished generators generate `B` under finite Boolean operations. -/
  generates : IsBooleanGenerating generator
  /-- Every satisfying assignment extends to a bounded lattice homomorphism. -/
  extend : ∀ {D : Type v} [BooleanAlgebra D] (d : S → D),
    (∀ e ∈ relations, e.Satisfies d) → BoundedLatticeHom B D
  /-- The extension sends each distinguished generator to its assigned value. -/
  extend_generator : ∀ {D : Type v} [BooleanAlgebra D] (d : S → D)
    (hd : ∀ e ∈ relations, e.Satisfies d) (s : S),
    extend d hd (generator s) = d s
  /-- The extension is unique among homomorphisms with the prescribed generator values. -/
  extend_unique : ∀ {D : Type v} [BooleanAlgebra D] (d : S → D)
    (hd : ∀ e ∈ relations, e.Satisfies d) (f : BoundedLatticeHom B D),
    (∀ s, f (generator s) = d s) → f = extend d hd

end Paper
