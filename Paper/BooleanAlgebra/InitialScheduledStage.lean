import Paper.BooleanAlgebra.InitialScheduledQuotient
import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.CCCEmbedding
import Mathlib.Order.Hom.CompleteLattice

/-!
# The initial stage with a killed countable cover

Source: the initial stage in the proof of Theorem 8.2, p. 61 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

namespace Paper

/-- The universe-local powerset initial stage is complete and ccc, has a countable dense
subalgebra, and has a countable cover killed by its map to the target.

Source: the initial-stage paragraph of Theorem 8.2, p. 61 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Use the free-ultrafilter quotient of the powerset of the natural numbers. A disjoint
family of nonempty subsets is countable: selecting one natural number in each member is
injective. The singleton family has join one and is killed by the quotient. Transport these
data along the powerset order isomorphism induced by the equivalence from lifted natural
numbers to natural numbers. This puts the stage in precisely the universe of the test family.
-/
theorem exists_initial_scheduled_stage (F : TestFamily.{u})
    (T : TargetData.{u, u, u} F) [Nontrivial T.Q] :
    ∃ (S : InsertionStage.{u}) (q : BoundedLatticeHom S.Carrier T.Q)
      (a : ℕ → S.Carrier),
      (S.dense : Set S.Carrier).Countable ∧ IsOrderDense (S.dense : Set S.Carrier) ∧
        BooleanAlgebra.IsCCC S.Carrier ∧ (⨆ n, a n) = ⊤ ∧ ∀ n, q (a n) = ⊥ := by
  classical
  obtain ⟨A, qNat, hAcount, hAdense, hqNat⟩ := exists_initial_scheduled_quotient F T
  have hccc : BooleanAlgebra.IsCCC (Set ℕ) := by
    intro s hpos hdisj
    have hne (a : s) : (a : Set ℕ).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (hpos a a.property)
    let pick (a : s) : ℕ := (hne a).choose
    have hpick (a : s) : pick a ∈ (a : Set ℕ) := (hne a).choose_spec
    have hinj : Function.Injective pick := by
      intro a b hab
      by_contra hneab
      have hd : Disjoint (a : Set ℕ) (b : Set ℕ) :=
        hdisj a.property b.property (fun he ↦ hneab (Subtype.ext he))
      exact Set.disjoint_left.mp hd (hpick a) (hab ▸ hpick b)
    exact Set.countable_iff_exists_injective.mpr ⟨pick, hinj⟩
  let e : Set (ULift.{u} ℕ) ≃o Set ℕ := (Equiv.ulift : ULift.{u} ℕ ≃ ℕ).toOrderIsoSet
  let D : BooleanSubalgebra (Set (ULift.{u} ℕ)) := A.map e.symm
  let S : InsertionStage.{u} := { Carrier := Set (ULift.{u} ℕ), dense := D }
  let q : BoundedLatticeHom S.Carrier T.Q := qNat.comp e
  let a : ℕ → S.Carrier := fun n ↦ e.symm {n}
  refine ⟨S, q, a, ?_, ?_, ?_, ?_, ?_⟩
  · exact hAcount.image e.symm
  · intro x hx
    have hex : ⊥ < e x := by simpa using e.strictMono hx
    obtain ⟨d, hd, hdpos, hdle⟩ := hAdense (e x) hex
    refine ⟨e.symm d, ⟨d, hd, rfl⟩, ?_, ?_⟩
    · simpa only [map_bot] using e.symm.strictMono hdpos
    · simpa using e.symm.monotone hdle
  · exact BooleanAlgebra.isCCC_of_injective_inf_bot e e.injective (map_bot e)
      (fun x y ↦ map_inf e x y) hccc
  · have hs : (⨆ n : ℕ, ({n} : Set ℕ)) = ⊤ := by ext n; simp
    change (⨆ n, e.symm ({n} : Set ℕ)) = ⊤
    rw [← e.symm.map_iSup, hs, map_top]
  · intro n
    change qNat (e (e.symm {n})) = ⊥
    rw [e.apply_symm_apply, hqNat]

end Paper
