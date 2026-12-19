import Paper.BooleanAlgebra.FiniteCofiniteDense
import Paper.BooleanAlgebra.GeneratedTermRepresentation
import Paper.BooleanAlgebra.TermCountable
import Paper.BooleanAlgebra.OrderDensity
import Paper.BooleanAlgebra.FreeUltrafilter
import Paper.BooleanAlgebra.Target

namespace Paper

universe u

/-- The powerset of `ℕ` with its countable dense singleton-generated subalgebra admits a
bounded lattice homomorphism into any nontrivial complete target that kills every singleton.
This packages the initial stage and quotient map used by the scheduled insertion recursion. -/
theorem exists_initial_scheduled_quotient (F : TestFamily.{u})
    (T : TargetData.{u, u, u} F) [Nontrivial T.Q] :
    ∃ (A : BooleanSubalgebra (Set ℕ))
      (q : BoundedLatticeHom (Set ℕ) T.Q),
      (A : Set (Set ℕ)).Countable ∧
        Paper.IsOrderDense (A : Set (Set ℕ)) ∧
          ∀ n : ℕ, q {n} = ⊥ := by
  obtain ⟨A, hAcount, hAdense⟩ :=
    BooleanAlgebra.exists_countable_dense_powerset_nat
  obtain ⟨χ, hχ, _U⟩ := existsFreeUltrafilterHom
  let bq : BoundedLatticeHom Bool T.Q :=
    { toFun := fun b ↦ if b then ⊤ else ⊥
      map_sup' := by intro a b; cases a <;> cases b <;> simp
      map_inf' := by intro a b; cases a <;> cases b <;> simp
      map_top' := by simp
      map_bot' := by simp }
  let q : BoundedLatticeHom (Set ℕ) T.Q := bq.comp χ
  refine ⟨A, q, hAcount, hAdense, ?_⟩
  intro n
  change bq (χ {n}) = ⊥
  rw [hχ n]
  rfl

end Paper
