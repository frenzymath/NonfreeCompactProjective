import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.PFilter
import Paper.BooleanAlgebra.TwoValuedPoints

/-!
# A free ultrafilter on the natural numbers

Source: Example 2.14, p. 7 of `literature/nonfree_tree_algebra_lecture.pdf`.

The power-set algebra is `Set ℕ`, and the two-element Boolean algebra is `Bool`, with
`false` as zero and `true` as one. We retain both the Boolean homomorphism and the
ultrafilter whose characteristic function it is. As in `Paper.twoValuedPoints`, a Boolean
ultrafilter is represented by an `Order.PFilter` whose dual ideal is maximal proper.
-/

namespace Paper

/-- Example 2.14 (A free ultrafilter on the natural numbers), p. 7 of
`literature/nonfree_tree_algebra_lecture.pdf`.

There is a Boolean homomorphism from the power set of `ℕ` to `Bool` that sends every
singleton to zero. It is the characteristic function of an ultrafilter containing all
cofinite sets; here cofinite means that the complement is finite.

Proof: The cofinite subsets form a proper filter. The whole set is cofinite since its
complement is empty. If a cofinite set is contained in another set, the latter's complement
is a subset of a finite set, hence finite. The complement of an intersection of two
cofinite sets is a union of two finite sets, hence finite. The empty set is not cofinite
because `ℕ` is infinite, so the filter is proper.

Apply the extension assertion of Lemma 2.13 (`Paper.twoValuedPoints`) to obtain an
ultrafilter `U` containing this filter. If a finite set belonged to `U`, its cofinite
complement would also belong to `U`, so their empty intersection would belong to `U`,
contradicting properness. Thus no finite set belongs to `U`.

The characteristic-function assertion of Lemma 2.13 supplies a Boolean homomorphism `χ`
with `χ A = true` exactly when `A ∈ U`. Explicitly, the filter axioms and properness give
preservation of one and zero, and membership of an intersection is equivalent to
membership of both factors, giving preservation of meets. The ultrafilter decision
property says exactly one of a set and its complement belongs to `U`, giving complement
preservation. De Morgan's law then gives join preservation. Each singleton is finite,
so it is outside `U` and has value `false`, as required.

For the consequence used later in the paper, each nonempty set contains a singleton,
which is a nonzero member of the kernel. No preservation of infinite joins is asserted:
all singletons map to zero although their union maps to one. -/
theorem existsFreeUltrafilterHom :
    ∃ χ : BoundedLatticeHom (Set ℕ) Bool,
      (∀ n : ℕ, χ {n} = false) ∧
      ∃ U : Order.PFilter (Set ℕ),
        U.dual.IsMaximal ∧
        (∀ A : Set ℕ, (Aᶜ).Finite → A ∈ U) ∧
        (∀ A : Set ℕ, χ A = true ↔ A ∈ U) := by
  let F : Order.PFilter (Set ℕ) := (Order.IsPFilter.of_def
    (F := {A : Set ℕ | (Aᶜ).Finite})
    ⟨Set.univ, by simp⟩
    (by
      intro A hA B hB
      refine ⟨A ∩ B, ?_, Set.inter_subset_left, Set.inter_subset_right⟩
      change (Aᶜ).Finite at hA
      change (Bᶜ).Finite at hB
      simpa only [Set.mem_ofPred_eq, Set.compl_inter] using hA.union hB)
    (by
      intro A B hAB hA
      exact hA.subset (Set.compl_subset_compl.mpr hAB))).toPFilter
  have hF : (⊥ : Set ℕ) ∉ F := by
    change ¬((∅ : Set ℕ)ᶜ).Finite
    simpa only [Set.compl_empty, Set.Infinite] using
      (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  obtain ⟨U, hFU, hU⟩ := (twoValuedPoints (Set ℕ)).1 F hF
  obtain ⟨χ, hχ⟩ := ((twoValuedPoints (Set ℕ)).2.1 (U : Set (Set ℕ))).mp ⟨U, hU, rfl⟩
  have hmem (A : Set ℕ) : χ A = true ↔ A ∈ U := by
    change χ A = true ↔ A ∈ (U : Set (Set ℕ))
    rw [hχ]
    rfl
  have hcofinite (A : Set ℕ) (hA : (Aᶜ).Finite) : A ∈ U := hFU hA
  refine ⟨χ, ?_, U, hU, hcofinite, hmem⟩
  intro n
  apply Bool.eq_false_of_not_eq_true
  intro hn
  have hnU := (hmem {n}).mp hn
  have hcomplU := hcofinite ({n}ᶜ) (by simp)
  have hempty : (⊥ : Set ℕ) ∈ U := by
    simpa using Order.PFilter.inf_mem hnU hcomplU
  exact hU.toIsProper.top_notMem hempty

end Paper
