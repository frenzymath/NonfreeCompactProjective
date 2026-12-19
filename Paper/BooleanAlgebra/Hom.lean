import Mathlib.Order.BooleanSubalgebra

/-!
# Boolean homomorphisms, embeddings, and subalgebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.5, page 4.

We use Mathlib's `BoundedLatticeHom B C` for a Boolean homomorphism between Boolean
algebras `B` and `C`. It preserves bottom, top, binary meet, and binary join by its
fields, and `map_compl'` gives preservation of complement. These are precisely the
five identities in Definition 2.5. An endomorphism has the same source and target;
an isomorphism can be represented by Mathlib's `OrderIso` between Boolean algebras.

We use Mathlib's `BooleanSubalgebra B` for a subalgebra. Its carrier contains bottom
and is closed under meet, join, and complement. It contains top because top is the
complement of bottom (`BooleanSubalgebra.top_mem`). Its subtype carries the inherited
Boolean algebra structure, and `BooleanSubalgebra.subtype` is the inclusion homomorphism.

The only additional name is `Paper.IsBooleanEmbedding`: injectivity of a Boolean
homomorphism. No nontriviality hypothesis is part of any of these notions.
-/

namespace Paper

/-- An embedding of Boolean algebras is an injective Boolean homomorphism.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.5, page 4.
The homomorphism identities are those of `BoundedLatticeHom`, with complement
preservation supplied by `map_compl'`; the extra condition says that distinct
elements have distinct images, exactly as in the paper.
-/
def IsBooleanEmbedding {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    (f : BoundedLatticeHom B C) : Prop :=
  Function.Injective f

end Paper
