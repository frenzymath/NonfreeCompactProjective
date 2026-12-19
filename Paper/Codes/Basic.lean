import Mathlib.ModelTheory.Syntax

/-!+# Finite and countable codes

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 3.18,
§3.6, p. 18 of `literature/nonfree_tree_algebra_lecture.pdf`.

Finite codes reuse Mathlib's first-order terms, with tree nodes as variables and
the alphabet's symbols as function symbols. No tree relations enter the syntax,
so `J` is just the type of nodes. The `Fin` indexing of an application's inputs
retains their order and permits zero inputs. Countable codes retain a whole
natural-number-indexed sequence of ordered pairs of finite codes. Their `Sup`
constructor is separate from the finite alphabet and imposes no equations.
-/

universe u v

namespace Paper

/-- The countable alphabet with a specified finite arity for each symbol fixed
in Definition 3.18, §3.6, p. 18. Empty alphabets and nullary symbols are allowed. -/
structure CodeAlphabet where
  /-- The symbols of the alphabet. -/
  Symbol : Type u
  /-- The alphabet is at most countable. -/
  countable_symbol : Countable Symbol
  /-- The number of ordered inputs of each symbol. -/
  arity : Symbol → ℕ

attribute [instance] CodeAlphabet.countable_symbol

/-- View the alphabet of Definition 3.18, p. 18, as a first-order language with
function symbols of their prescribed arities and no relation symbols. -/
abbrev CodeAlphabet.language (A : CodeAlphabet.{u}) : FirstOrder.Language.{u, 0} where
  Functions n := {s : A.Symbol // A.arity s = n}
  Relations _ := Empty

/-- A finite code over the nodes `J`, as in Definition 3.18, p. 18: a node or a
finite symbol application to ordered finite subcodes. This is Mathlib's term
type, so only finitely many applications occur and no algebraic identifications
are imposed. -/
abbrev FiniteCode (A : CodeAlphabet.{u}) (J : Type v) : Type (max u v) :=
  A.language.Term J

/-- A node is a finite code (Definition 3.18, p. 18). -/
def FiniteCode.node {A : CodeAlphabet.{u}} {J : Type v} (j : J) : FiniteCode A J :=
  FirstOrder.Language.Term.var j

/-- Apply a symbol to its ordered inputs (Definition 3.18, p. 18). For a symbol
of arity zero the input function has empty domain, producing a constant code. -/
def FiniteCode.app {A : CodeAlphabet.{u}} {J : Type v} (s : A.Symbol)
    (inputs : Fin (A.arity s) → FiniteCode A J) : FiniteCode A J :=
  FirstOrder.Language.Term.func ⟨s, rfl⟩ inputs

/-- A countable code `Sup((τₙ, τ'ₙ)ₙ<ω)` from Definition 3.18, p. 18. The two
finite codes at each index and the order of the indices are part of the syntax.
Only finite codes may occur in these pairs; `Sup` cannot be nested here. -/
structure CountableCode (A : CodeAlphabet.{u}) (J : Type v) where
  sup ::
  /-- The ordered pairs of finite codes, in their original sequence order. -/
  pairs : ℕ → FiniteCode A J × FiniteCode A J

/-- A code is either finite or countable, the two forms of Definition 3.18,
p. 18. The countable form is tagged separately, even for a constant sequence. -/
inductive Code (A : CodeAlphabet.{u}) (J : Type v) : Type (max u v)
  /-- Include a finite code without adding a symbol to its syntax. -/
  | finite (code : FiniteCode A J)
  /-- Include a countable code, whose constructor is the separate symbol `Sup`. -/
  | countable (code : CountableCode A J)

/-- A code has the finite form of Definition 3.18, p. 18. In particular a `Sup`
code is not finite, regardless of how many different subcodes its pairs use. -/
def Code.IsFinite {A : CodeAlphabet.{u}} {J : Type v} : Code A J → Prop
  | .finite _ => True
  | .countable _ => False

end Paper
