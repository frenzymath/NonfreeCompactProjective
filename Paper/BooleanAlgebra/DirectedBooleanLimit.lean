import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Algebraic direct limits of Boolean embeddings

Source: the explicit disjoint-union construction following Lemma 7.10, printed p. 49
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

namespace Paper.BooleanAlgebra

/-- A nonempty directed diagram of Boolean embeddings has an algebraic direct limit
covered by its stage images, with the disjoint-union cardinal bound.

Source: the construction following Lemma 7.10, p. 49 of
`literature/nonfree_tree_algebra_lecture.pdf`, and the disjoint-union count in Lemma 8.6,
p. 60. Mathlib's `DirectLimit` is exactly the quotient of tagged representatives by
eventual equality. Regard each Boolean algebra as a Boolean ring, form that direct limit,
and observe by representative induction that multiplication remains idempotent. Turning
back gives a Boolean algebra and the canonical Boolean maps. Eventual equality and
injectivity of the transition maps prove injectivity of the canonical maps. Every quotient
class has a representative, so the tagged-representative map is surjective; its domain has
cardinality the sum of the stage cardinalities. No completion, ccc, or regularity assumption
is needed here; the index can have a last element and the algebras may be trivial. -/
theorem exists_directedBooleanLimit {ι : Type u} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] (A : ι → Type u) [∀ i, BooleanAlgebra (A i)]
    (f : ∀ i j, i ≤ j → BoundedLatticeHom (A i) (A j))
    (hid : ∀ i, f i i le_rfl = BoundedLatticeHom.id (A i))
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk))
    (hinj : ∀ i j h, Function.Injective (f i j h)) :
    ∃ (B : Type u) (_ : BooleanAlgebra B) (j : ∀ i, BoundedLatticeHom (A i) B),
      (∀ i, Function.Injective (j i)) ∧
      (∀ i k h, (j k).comp (f i k h) = j i) ∧
      (∀ x : B, ∃ i a, j i a = x) ∧
      Cardinal.mk B ≤ Cardinal.sum (fun i ↦ Cardinal.mk (A i)) := by
  classical
  let AR (i : ι) := AsBoolRing (A i)
  let fR (i j : ι) (h : i ≤ j) : AR i →+* AR j := (f i j h).asBoolRing
  let : DirectedSystem AR (fun i j h ↦ fR i j h) :=
    { map_self := by
        intro i x
        exact congrArg toBoolRing (DFunLike.congr_fun (hid i) (ofBoolRing x))
      map_map := by
        intro k j i hij hjk x
        exact congrArg toBoolRing (DFunLike.congr_fun (hcomp i j k hij hjk)
          (ofBoolRing x)) }
  let R := DirectLimit AR fR
  let : BooleanRing R :=
    { (inferInstance : Ring R) with
      isIdempotentElem := by
        intro x
        induction x using DirectLimit.induction with
        | _ i x =>
          change (⟦⟨i, x⟩⟧ : R) * ⟦⟨i, x⟩⟧ = ⟦⟨i, x⟩⟧
          rw [DirectLimit.mul_def, BooleanRing.mul_self] }
  let B := AsBoolAlg R
  let j (i : ι) : BoundedLatticeHom (A i) B :=
    (DirectLimit.Ring.of AR fR i).asBoolAlg.comp
      (OrderIso.asBoolAlgAsBoolRing (A i)).symm
  have hj (i : ι) (a : A i) : j i a = toBoolAlg (⟦⟨i, toBoolRing a⟩⟧ : R) := rfl
  have hjinj (i : ι) : Function.Injective (j i) := by
    intro a b hab
    apply (toBoolRing : A i ≃ AR i).injective
    apply DirectLimit.mk_injective fR (fun k l h ↦ ?_) i
    · exact (toBoolAlg : R ≃ B).injective hab
    · intro x y hxy
      exact (ofBoolRing : AR k ≃ A k).injective
        (hinj k l h ((ofBoolRing : AR l ≃ A l).injective hxy))
  have hjcomp (i k : ι) (h : i ≤ k) : (j k).comp (f i k h) = j i := by
    ext a
    change toBoolAlg (⟦⟨k, fR i k h (toBoolRing a)⟩⟧ : R) =
      toBoolAlg (⟦⟨i, toBoolRing a⟩⟧ : R)
    exact congrArg toBoolAlg (DirectLimit.mk_apply ..)
  have hcover (x : B) : ∃ i a, j i a = x := by
    obtain ⟨i, a, ha⟩ := DirectLimit.exists_eq_mk fR (ofBoolAlg x)
    exact ⟨i, ofBoolRing a, congrArg toBoolAlg ha.symm⟩
  refine ⟨B, inferInstance, j, hjinj, hjcomp, hcover, ?_⟩
  calc
    Cardinal.mk B ≤ Cardinal.mk (Σ i, A i) :=
      Cardinal.mk_le_of_surjective (f := fun x : Σ i, A i ↦ j x.1 x.2)
        (fun x ↦ by obtain ⟨i, a, ha⟩ := hcover x; exact ⟨⟨i, a⟩, ha⟩)
    _ = Cardinal.sum (fun i ↦ Cardinal.mk (A i)) := Cardinal.mk_sigma _

end Paper.BooleanAlgebra
