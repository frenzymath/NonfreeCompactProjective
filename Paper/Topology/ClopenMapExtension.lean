import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Clopen

/-!
# Extending a map from a clopen subspace

This elementary gluing fact is used in the branch argument in the proof of
Theorem 10.14, Step 2, p. 71 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- A map from a clopen subspace extends to a nonempty target.

Source: elementary gluing, used in Theorem 10.14, Step 2, p. 71.
Proof: extend by a fixed target point on the complement. The two restrictions
are continuous, and their domains are open and cover the whole space.
-/
theorem exists_continuousMap_extension_of_isClopen
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    {U : Set X} (hU : IsClopen U) (f : C(U, Y)) :
    ∃ F : C(X, Y), ∀ x : U, F x = f x := by
  classical
  let y₀ : Y := Classical.choice inferInstance
  let F : X → Y := Function.extend Subtype.val f (fun _ ↦ y₀)
  have hon : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert f.continuous using 1
    funext x
    exact Subtype.val_injective.extend_apply f (fun _ ↦ y₀) x
  have hoff : ContinuousOn F Uᶜ := by
    apply continuousOn_const.congr
    intro x hx
    exact Function.extend_apply' _ _ _ (by simpa using hx)
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← Set.union_compl_self U]
    exact hon.union_of_isOpen hoff hU.isOpen hU.compl.isOpen
  exact ⟨⟨F, hF⟩, fun x ↦ Subtype.val_injective.extend_apply f (fun _ ↦ y₀) x⟩

end Paper
