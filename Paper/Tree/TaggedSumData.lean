import Paper.Tree.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Data of the ordinal-block tagged sum

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pages 26–27.
Only the first coordinate is translated. Later coordinates retain their underlying ordinal
values, while their membership proofs are transported to the ambient label set. The common-root
union is defined as an actual set of these shifted nodes; its tree closure is a separate theorem.
-/

noncomputable section

namespace Paper.TaggedSum

universe u

/-- The ambient labels of Definition 4.11, pages 26–27: the original labels below `lam`
together with the labels in every block tagged by a member of `H`. -/
def labels (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) : Set (Ordinal.{u}) :=
  Set.Iio lam ∪ {b | ∃ xi ∈ H, ∃ a < lam, b = lam * xi + a}

/-- Inclusion of an original scalar into the ambient labels of Definition 4.11, pages 26–27.
Its underlying ordinal is unchanged. -/
def inclusion (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) :
    Scalar (Set.Iio lam) ↪o Scalar (labels lam H) where
  toFun a := ⟨a.val, Or.inl a.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (congrArg (fun c : Scalar (labels lam H) ↦ c.val) h)
  map_rel_iff' := Iff.rfl

/-- Translation into the block tagged by `xi`, as in Definition 4.11, pages 26–27.
Strict increase of ordinal addition in its right argument supplies the order-embedding proof;
the scalar data are the literal ordinal `lam * xi + a`. -/
def blockEmbedding (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H) :
    Scalar (Set.Iio lam) ↪o Scalar (labels lam H) :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ ⟨lam * xi.val + a.val,
      Or.inr ⟨xi.val, xi.property, a.val, a.property, rfl⟩⟩)
    (fun a b h ↦ show lam * xi.val + a.val < lam * xi.val + b.val from
      add_lt_add_right (show a.val < b.val from h) (lam * xi.val))

/-- The literal first-coordinate shift from Definition 4.11, pages 26–27. The root is fixed.
A scalar-only terminal has its scalar shifted. Every other nonroot node has its first triple
shifted entrywise; later triples and the final scalar keep their original ordinal values.
The codomain's `RawNode` constructors and composed order embeddings enforce valid node shapes. -/
def shift (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H) :
    RawNode (Set.Iio lam) → RawNode (labels lam H)
  | .root => .root
  | .terminal [] a => .terminal [] (blockEmbedding lam H xi a)
  | .terminal (t :: ts) a =>
      .terminal ((t.trans (blockEmbedding lam H xi)) ::
        ts.map (fun s ↦ s.trans (inclusion lam H))) (inclusion lam H a)
  | .branch f =>
      .branch (fun i ↦ if i = 0 then (f i).trans (blockEmbedding lam H xi)
        else (f i).trans (inclusion lam H))

/-- The common root and all shifted nonroot members of the chosen summands, exactly as in
Definition 4.11, pages 26–27. This is only the carrier set; restriction closure is proved
separately, so no tree property is assumed as part of the construction data. -/
def carrier (lam : Ordinal.{u}) (H : Set (Ordinal.{u}))
    (K : H → Tree (Set.Iio lam)) : Set (RawNode (labels lam H)) :=
  {w | w = .root ∨ ∃ xi : H, ∃ v : RawNode (Set.Iio lam),
    v ∈ K xi ∧ v ≠ .root ∧ shift lam H xi v = w}

end Paper.TaggedSum
