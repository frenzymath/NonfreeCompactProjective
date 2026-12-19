import Paper.BooleanAlgebra.RegularIdeal
import Paper.BooleanAlgebra.AnnihilatorIdeal
import Paper.BooleanAlgebra.AnnihilatorClosure
import Paper.BooleanAlgebra.AnnihilatorDensity

/-!
# Annihilator complements of regular ideals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 6.5, p. 37,
the final paragraph of the Boolean-lattice verification.

The complement laws are stated using the existing inclusion order. The intersection is
the zero ideal, and any regular common upper bound is the improper ideal. Thus, once the
complete lattice is constructed, the meet is bottom and the join is top. No lattice or
Boolean structure on `RegularIdeal A` is assumed in order to state these laws.
-/

namespace Paper.BooleanAlgebra.RegularIdeal

/-- The annihilator of a regular ideal is regular and is its lattice complement.

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`,
the paragraph beginning "Finally, I ∩ I⊥ = {0}".

The witness `J` has exactly the annihilator as its underlying set. The second conjunct
is the meet law. The final conjunct is the join law in terms of common upper bounds:
every regular ideal containing both `I` and `J` must be all of `A`. Since the improper
ideal is the top element of the complete lattice of regular ideals, this says that
their join is top. In particular, the statement makes no claim that their set union
is all of `A`.

Proof: The annihilator-ideal theorem makes the annihilator of `I` an order ideal, and
the triple-annihilator identity says that it is fixed by double annihilation. It
therefore defines a regular ideal `J` with the asserted underlying set.

If `a` belongs to both `I` and `J`, annihilation applied to `a ∈ I` gives `a ⊓ a = ⊥`.
Idempotence of meet then gives `a = ⊥`. Conversely, bottom belongs to every order ideal,
so the intersection is exactly `{⊥}`.

For the join law, let `d` be positive. If `d ⊓ x` is positive for some `x ∈ I`, that
meet belongs to `I` by downward closure and is a positive element below `d`. Otherwise
`d ⊓ x = ⊥` for every `x ∈ I`, so `d` belongs to `J` and is itself such a positive
element. Thus every positive `d ≤ a`, for every `a ∈ A`, has a positive element of
`I` or `J` below it. The regular-ideal join test puts every `a` in their join. Any
regular common upper bound `K` contains this join, hence contains all of `A`, proving
the final conjunct. These arguments include the zero and improper ideals and the
trivial Boolean algebra.
-/
theorem exists_annihilator_complement {A : Type*} [BooleanAlgebra A] (I : RegularIdeal A) :
    ∃ J : RegularIdeal A,
      (J.val : Set A) = upperPolar (fun x a : A ↦ a ⊓ x = ⊥) (I.val : Set A) ∧
      (I.val : Set A) ∩ (J.val : Set A) = {⊥} ∧
      ∀ K : RegularIdeal A, I ≤ K → J ≤ K → (K.val : Set A) = Set.univ := by
  let P : Set A := upperPolar (fun x a : A ↦ a ⊓ x = ⊥) (I.val : Set A)
  have hPideal : Order.IsIdeal P := by
    exact Paper.BooleanAlgebra.annihilator_isIdeal (I.val : Set A)
  have htriple :=
    (Paper.annihilator_closure (A := A) (I.val : Set A) (I.val : Set A)).2.2.1
  let J : RegularIdeal A :=
    ⟨hPideal.toIdeal, by
      change P = upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
        (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) P)
      exact htriple.symm⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · change P = upperPolar (fun x a : A ↦ a ⊓ x = ⊥) (I.val : Set A)
    rfl
  · apply Set.Subset.antisymm
    · intro a ha
      rcases ha with ⟨haI, haJ⟩
      have haa : a ⊓ a = ⊥ := by
        exact haJ haI
      have ha0 : a = ⊥ := by
        simpa only [inf_idem] using haa
      simp [ha0]
    · intro a ha
      have ha0 : a = ⊥ := by simpa using ha
      subst a
      exact ⟨Order.Ideal.bot_mem I.val, Order.Ideal.bot_mem J.val⟩
  · intro K hIK hJK
    apply Set.eq_univ_of_forall
    intro a
    by_contra hka
    obtain ⟨d, hd, hda, hdisj⟩ :=
      (Paper.annihilator_density_test (K.val : Order.Ideal A) a).2 K.property hka
    have hdJ : d ∈ (J.val : Set A) := by
      change d ∈ P
      intro x hx
      exact hdisj x (hIK hx)
    have hdK : d ∈ (K.val : Set A) := hJK hdJ
    have hdd : d ⊓ d = ⊥ := hdisj d hdK
    exact hd.ne' (by simpa only [inf_idem] using hdd)

end Paper.BooleanAlgebra.RegularIdeal
