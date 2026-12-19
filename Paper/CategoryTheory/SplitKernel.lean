import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Sites.Limits
import Paper.CategoryTheory.SitePair

/-!
# The complementary projection onto a split kernel

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph before
Theorem 10.14, printed p. 70, and the last paragraph of the proof of
Proposition 10.16, printed p. 73.

The split kernel is Mathlib's `kernel f`, with its existing inclusion
`kernel.ι f`; no new kernel notion is introduced.  A specified splitting
`e : SplitEpi f` determines the complementary projection.  Lean's composition
order writes the paper's equations `jπ = id - sf` and `πj = id` as
`π ≫ kernel.ι f = 𝟙 M - f ≫ e.section_` and
`kernel.ι f ≫ π = 𝟙 (kernel f)`.

The construction works in every preadditive category with the given kernel,
so in particular in either bounded abelian sheaf category from `SitePair`.
It uses no sheafification or extra cardinal hypotheses.  The bilimit bicone
records the direct sum decomposition with precisely the specified section.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace Paper

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {M N : C} (f : M ⟶ N) (e : SplitEpi f)

/-- The complementary endomorphism is killed by `f`.

Source: the paragraph before Theorem 10.14, p. 70.
Proof: distribute composition over subtraction and use `e.section_ ≫ f = 𝟙 N`.
-/
theorem splitKernelComplement_condition : (𝟙 M - f ≫ e.section_) ≫ f = 0 := by
  simp [sub_comp, Category.assoc]

variable [HasKernel f]

/-- The projection onto the kernel complementary to the specified section.

Source: the paragraph before Theorem 10.14, p. 70.  This is the universal
kernel lift of `𝟙 M - f ≫ e.section_`, using the named annihilation theorem.
-/
noncomputable def splitKernelProjection : M ⟶ kernel f :=
  kernel.lift f (𝟙 M - f ≫ e.section_) (splitKernelComplement_condition f e)

/-- Projecting to the kernel and then including gives the complementary idempotent.

Source: the paragraph before Theorem 10.14, p. 70.
Proof: this is the factorization equation for the universal kernel lift.
-/
@[reassoc (attr := simp)]
theorem splitKernelProjection_ι :
    splitKernelProjection f e ≫ kernel.ι f = 𝟙 M - f ≫ e.section_ :=
  kernel.lift_ι _ _ _

/-- The complementary projection retracts the kernel inclusion.

Source: the paragraph before Theorem 10.14, p. 70.
Proof: compose both sides with the monomorphism `kernel.ι f`, substitute the
factorization equation, and use `kernel.ι f ≫ f = 0`.
-/
@[reassoc (attr := simp)]
theorem kernel_ι_splitKernelProjection :
    kernel.ι f ≫ splitKernelProjection f e = 𝟙 (kernel f) := by
  apply (cancel_mono (kernel.ι f)).1
  rw [Category.assoc, splitKernelProjection_ι]
  simp [comp_sub]

/-- The specified section has zero component in the complementary kernel.

Source: the complementary direct summand in Proposition 10.16, p. 73.
Proof: compose with the monic kernel inclusion and use the factorization
equation and `e.section_ ≫ f = 𝟙 N`.
-/
@[reassoc (attr := simp)]
theorem section_splitKernelProjection : e.section_ ≫ splitKernelProjection f e = 0 := by
  apply (cancel_mono (kernel.ι f)).1
  rw [Category.assoc, splitKernelProjection_ι]
  simp [comp_sub]

/-- The two complementary summand projectors add to the identity.

Source: Proposition 10.16, last paragraph of the proof, p. 73.
Proof: substitute `π ≫ kernel.ι f = 𝟙 M - f ≫ e.section_` and cancel subtraction.
-/
theorem splitKernel_total :
    splitKernelProjection f e ≫ kernel.ι f + f ≫ e.section_ = 𝟙 M := by
  simp

/-- The split kernel and the quotient, with the original object as their direct sum.

Source: Proposition 10.16, last paragraph of the proof, p. 73.  The four
structure equations are the retraction identity, the kernel equation, the
vanishing section component, and the specified splitting identity.
-/
noncomputable def splitKernelBicone : BinaryBicone (kernel f) N where
  pt := M
  fst := splitKernelProjection f e
  snd := f
  inl := kernel.ι f
  inr := e.section_
  inl_fst := kernel_ι_splitKernelProjection f e
  inl_snd := kernel.condition f
  inr_fst := section_splitKernelProjection f e
  inr_snd := e.id

/-- The split-kernel bicone is both a product and a coproduct.

Source: the direct sum assertion used in Proposition 10.16, p. 73.
Proof: its two complementary projectors add to the identity by
`splitKernel_total`; Mathlib's preadditive binary bilimit criterion applies.
-/
noncomputable def splitKernelBiconeIsBilimit : (splitKernelBicone f e).IsBilimit :=
  isBinaryBilimitOfTotal _ (splitKernel_total f e)

/-- The resulting isomorphism to the chosen direct sum, whenever one is chosen.

Source: the direct sum assertion used in Proposition 10.16, p. 73.
The two product cones are limiting, so uniqueness of limits supplies the
isomorphism.  `splitKernelBiconeIsBilimit` already gives a direct sum without
assuming a global choice of binary biproducts.
-/
noncomputable def splitKernelIsoBiprod [HasBinaryBiproduct (kernel f) N] :
    M ≅ kernel f ⊞ N :=
  (splitKernelBiconeIsBilimit f e).isLimit.conePointUniqueUpToIso
    (BinaryBiproduct.isLimit (kernel f) N)

end Paper
