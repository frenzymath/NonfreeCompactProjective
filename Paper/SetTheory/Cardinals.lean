import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic

/-!
# The fixed cardinals for the tree construction

Source: `literature/nonfree_tree_algebra_lecture.pdf`, page 23, immediately after
Definition 4.4. The paper fixes `c = 2 ^ aleph_0`, `theta = 2 ^ c`, and `lambda = theta^+`.

`c` is an abbreviation for Mathlib's continuum. The other two constants use Mathlib's
cardinal power and cardinal successor. For ordinal labels and indices, use `c.ord`,
`theta.ord`, and `lam.ord`; in particular, `lam.ord` is the initial ordinal of the
successor cardinal, rather than the ordinal successor of `theta.ord`.
No continuum hypothesis or cardinal arithmetic identities are assumed here.
-/

universe u

namespace Paper.Cardinals

/-- The cardinal `c = 2 ^ aleph_0` fixed after Definition 4.4, page 23 of
`literature/nonfree_tree_algebra_lecture.pdf`. This reuses Mathlib's continuum. -/
abbrev c : Cardinal.{u} := Cardinal.continuum.{u}

/-- The cardinal `theta = 2 ^ c` fixed after Definition 4.4, page 23 of
`literature/nonfree_tree_algebra_lecture.pdf`. -/
noncomputable def theta : Cardinal.{u} := 2 ^ c.{u}

/-- The cardinal `lambda = theta^+` fixed after Definition 4.4, page 23 of
`literature/nonfree_tree_algebra_lecture.pdf`. `Order.succ` is taken in the cardinal order. -/
noncomputable def lam : Cardinal.{u} := Order.succ theta.{u}

end Paper.Cardinals
