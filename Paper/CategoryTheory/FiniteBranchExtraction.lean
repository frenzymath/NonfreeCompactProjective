import Targets.FiniteBranchRepresentations
import Paper.Topology.ClopenMapExtension
import Paper.Topology.FiniteBranchClopenSurjection

/-!
# Extracting a clopen surjection from a finite identity decomposition

Source: Theorem 10.14, Step 2, p. 71 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite
open scoped BigOperators

namespace Paper

/-- A finite decomposition of the identity by free condensed morphisms whose
outgoing maps kill a closed set yields an off-set clopen surjection.

Source: Theorem 10.14, Step 2, p. 71. Proof: choose finite branch
representations for both directions and extend all branches continuously by
constants outside their clopen domains. For a point `t`, take the coefficient
of `[t]` in the identity decomposition. If no branch pair passes outside `R`
and returns to `t`, each incoming branch value in `R` is killed, while every
other incoming value has outgoing coefficient zero at `t`. Additivity then
gives coefficient zero for the composite, contrary to coefficient one in
`[t]`. This argument permits cancellation and repeated branch values. The
finitely many resulting branch pairs cover `T`, so the locally closed cover
and clopen neighborhood argument gives the desired surjection.
-/
theorem exists_clopen_surjection_of_finite_identity_decomposition
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (S T : TestSpaceCategory κ) [Nonempty S.obj] [Nonempty T.obj]
    [ExtremallyDisconnected S.obj] [ExtremallyDisconnected T.obj]
    (R : Set S.obj) (hR : IsClosed R) (m : ℕ)
    (α : Fin m → (freeCondensedAbelian hκ T ⟶ freeCondensedAbelian hκ S))
    (β : Fin m → (freeCondensedAbelian hκ S ⟶ freeCondensedAbelian hκ T))
    (hidentity : ∑ k, α k ≫ β k = 𝟙 (freeCondensedAbelian hκ T))
    (hkill : ∀ k s, s ∈ R →
      (β k).hom.app (op (pointTestSpace hκ))
        (freeCondensedBracket hκ S (pointTestSpace hκ) (testSpacePointMap hκ S s)) = 0) :
    ∃ (C : Set S.obj) (V : Set T.obj),
      IsClopen C ∧ C.Nonempty ∧ IsClopen V ∧ V.Nonempty ∧
        Disjoint C R ∧ ∃ q : C(C, V), Function.Surjective q := by
  classical
  let A := fun k ↦ Classical.choice
    (((finiteBranchRepresentations hκ T S).2 inferInstance (α k)).1)
  let B := fun k ↦ Classical.choice
    (((finiteBranchRepresentations hκ S T).2 inferInstance (β k)).1)
  have ha := fun k ↦ ((finiteBranchRepresentations hκ T S).2
    inferInstance (α k)).2 (A k)
  have hb := fun k ↦ ((finiteBranchRepresentations hκ S T).2
    inferInstance (β k)).2 (B k)
  choose f hf using fun k p a ↦ exists_continuousMap_extension_of_isClopen
    ((A k).piece p).isClopen
    (⟨((A k).branch p a).hom, by fun_prop⟩ :
      C((A k).piece p, S.obj))
  choose g hg using fun k p a ↦ exists_continuousMap_extension_of_isClopen
    ((B k).piece p).isClopen
    (⟨((B k).branch p a).hom, by fun_prop⟩ :
      C((B k).piece p, T.obj))
  let J := Σ k : Fin m,
    (Σ p : Fin (A k).pieceCount, Fin ((A k).branchCount p)) ×
    (Σ p : Fin (B k).pieceCount, Fin ((B k).branchCount p))
  let F : J → C(T.obj, S.obj) := fun j ↦ f j.1 j.2.1.1 j.2.1.2
  let G : J → C(S.obj, T.obj) := fun j ↦ g j.1 j.2.2.1 j.2.2.2
  apply exists_clopen_surjection_of_finite_branch_pairs R hR F G
  intro t
  by_contra hpair
  let eS := freeCondensedPointEquiv hκ S
  let eT := freeCondensedPointEquiv hκ T
  let pt := op (pointTestSpace hκ)
  let brS := fun s ↦ freeCondensedBracket hκ S (pointTestSpace hκ)
    (testSpacePointMap hκ S s)
  let brT := fun t ↦ freeCondensedBracket hκ T (pointTestSpace hκ)
    (testSpacePointMap hκ T t)
  have heS : ∀ s, eS (FreeAbelianGroup.of s) = brS s := by
    intro s
    exact FreeAbelianGroup.lift_apply_of _ _
  have heT : ∀ t, eT (FreeAbelianGroup.of t) = brT t := by
    intro t
    exact FreeAbelianGroup.lift_apply_of _ _
  let δ : FreeAbelianGroup T.obj →+ ℤ :=
    FreeAbelianGroup.lift (fun z ↦ if z = t then 1 else 0)
  let ev : (freeCondensedAbelian hκ T ⟶ freeCondensedAbelian hκ T) →+
      FreeAbelianGroup T.obj :=
    { toFun := fun φ ↦ eT.symm (φ.hom.app pt (brT t))
      map_zero' := eT.symm.map_zero
      map_add' := fun φ ψ ↦ eT.symm.map_add _ _ }
  have hid : ∑ k, δ (eT.symm
      ((β k).hom.app pt ((α k).hom.app pt (brT t)))) = 1 := by
    have hh := congrArg (fun φ ↦ δ (ev φ)) hidentity
    simp only [map_sum] at hh
    have hr : δ (ev (𝟙 _)) = 1 := by
      change δ (eT.symm (brT t)) = 1
      rw [← heT t, eT.symm_apply_apply]
      simp [δ]
    exact hh.trans hr
  have hzero : ∀ k, δ (eT.symm
      ((β k).hom.app pt ((α k).hom.app pt (brT t)))) = 0 := by
    intro k
    obtain ⟨p, hp⟩ : ∃ p, t ∈ (A k).piece p := by
      have ht : t ∈ ⋃ p, ((A k).piece p : Set T.obj) := by
        rw [(A k).covers]
        trivial
      exact Set.mem_iUnion.mp ht
    let x : (clopenTestSpace T ((A k).piece p)).obj := ⟨t, hp⟩
    have hin : (α k).hom.app pt (brT t) =
        eS (∑ a, (A k).coeff p a • FreeAbelianGroup.of (((A k).branch p a).hom x)) :=
      eS.symm_apply_eq.mp (ha k p x)
    let L : FreeAbelianGroup S.obj →+ ℤ :=
      δ.comp (eT.symm.toAddMonoidHom.comp
        (((β k).hom.app pt).hom.comp eS.toAddMonoidHom))
    rw [hin]
    change L (∑ a, (A k).coeff p a •
      FreeAbelianGroup.of (((A k).branch p a).hom x)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_zsmul]
    suffices hL : L (FreeAbelianGroup.of (((A k).branch p a).hom x)) = 0 by
      rw [hL, zsmul_zero]
    let s : S.obj := ((A k).branch p a).hom x
    change δ (eT.symm ((β k).hom.app pt (eS (FreeAbelianGroup.of s)))) = 0
    rw [heS]
    by_cases hs : s ∈ R
    · rw [hkill k s hs, map_zero, map_zero]
    obtain ⟨q, hq⟩ : ∃ q, s ∈ (B k).piece q := by
      have hs' : s ∈ ⋃ q, ((B k).piece q : Set S.obj) := by
        rw [(B k).covers]
        trivial
      exact Set.mem_iUnion.mp hs'
    let y : (clopenTestSpace S ((B k).piece q)).obj := ⟨s, hq⟩
    rw [hb k q y, map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [map_zsmul]
    have hne : ((B k).branch q b).hom y ≠ t := by
      intro heq
      apply hpair
      refine ⟨⟨k, ⟨⟨p, a⟩, ⟨q, b⟩⟩⟩, ?_, ?_⟩
      · change f k p a t ∉ R
        rw [hf k p a x]
        exact hs
      · change g k q b (f k p a t) = t
        rw [hf k p a x]
        change g k q b s = t
        exact (hg k q b y).trans heq
    simp [δ, hne]
  rw [Finset.sum_eq_zero (fun k _ ↦ hzero k)] at hid
  exact zero_ne_one hid

end Paper
