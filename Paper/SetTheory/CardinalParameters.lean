import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Cardinal parameters and short tuples

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.4, p. 23,
and the tuple notation in §4.3, p. 27.

The paper's `c` is Mathlib's `Cardinal.continuum`, defined as `2 ^ Cardinal.aleph0`.
The two further parameters below are cardinals. Whenever a parameter bounds ordinals,
use its initial ordinal, given by `Cardinal.ord`; in particular the ambient label bound
is `Paper.lambda.ord`, and the short-tuple length bound is `Cardinal.continuum.ord`.
Cardinal exponentiation and the successor cardinal reuse Mathlib's operations.

`ShortTuple J` retains an ordinal length together with its ordered entries, realizing
the disjoint union of the function spaces `J^ρ` over `ρ < c`. Its entry domain is
Mathlib's small well-ordered representative `ρ.ToType`, whose order type is exactly `ρ`.
There is no identification of tuples of different lengths or permutation of entries.
-/

universe u v

namespace Paper

/-- The cardinal `θ = 2^c` of Definition 4.4, p. 23, where
`c = Cardinal.continuum = 2 ^ Cardinal.aleph0`. Use `theta.ord` for ordinal bounds. -/
def theta : Cardinal.{u} :=
  2 ^ Cardinal.continuum.{u}

/-- The cardinal `λ = θ⁺` of Definition 4.4, p. 23. This is the successor
cardinal of `theta`, not its ordinal successor. Its initial ordinal is `lambda.ord`. -/
noncomputable def lambda : Cardinal.{u} :=
  Order.succ theta.{u}

/-- A tuple in the paper's `<c J` (§4.3, p. 27): an ordinal length `ρ < c` and
a function `ρ → J`. Here a cardinal used as a length bound is its initial ordinal
(Definition 3.2, pp. 10–11). The length is retained, including for empty tuples. -/
structure ShortTuple (J : Type v) : Type (max (u + 1) v) where
  /-- The ordinal length `ρ` of the tuple (§4.3, p. 27). -/
  length : Ordinal.{u}
  /-- The strict bound `ρ < c`, read as an initial-ordinal bound (§4.3, p. 27). -/
  length_lt : length < Cardinal.continuum.{u}.ord
  /-- The ordered entries of the tuple, indexed by `ρ` (§4.3, p. 27). -/
  entries : length.ToType → J

end Paper
