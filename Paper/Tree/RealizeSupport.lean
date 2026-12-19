import Paper.Tree.AtomicType

/-!
# Formula realization depends only on its free-name support

Source: the support discussion of Proposition 3.7 and the atomic-test argument for
Lemma 4.19, pp. 14 and 34 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace FirstOrder.Language.BoundedFormula

universe u v w x

/-- Agreement on the recorded free names suffices for equal truth values, with the
same bound-variable assignment. Source: Proposition 3.7 and the proof of Lemma 4.19,
pp. 14 and 34 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: induction on terms shows equal values when assignments agree on the term's
support. Variables use either the free-name hypothesis or the common bound assignment;
function applications use the induction hypothesis on each argument. Induction on
formulas then treats equality and relations using this term fact, implication using
the union of supports, and a quantifier using the same value for its new bound variable.
The argument applies to all formulas and arbitrary first-order languages. -/
theorem realize_iff_of_freeNameSupport_eqOn
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type x}
    {n : ℕ} (φ : L.BoundedFormula α n) (a a' : α → M) (xs : Fin n → M)
    (h : ∀ i ∈ φ.freeNameSupport, a i = a' i) :
    φ.Realize a xs ↔ φ.Realize a' xs := by
  have ht : ∀ {m : ℕ} (t : L.Term (α ⊕ Fin m)) (ys : Fin m → M),
      (∀ i ∈ t.freeNameSupport, a i = a' i) →
      t.realize (Sum.elim a ys) = t.realize (Sum.elim a' ys) := by
    intro m t ys
    induction t with
    | var z =>
        intro hz
        cases z with
        | inl i => exact hz i (Set.mem_singleton i)
        | inr i => rfl
    | func f ts ih =>
        intro hz
        apply congrArg (Structure.funMap f)
        funext j
        exact ih j (fun i hi ↦ hz i (Set.mem_iUnion.mpr ⟨j, hi⟩))
  induction φ with
  | falsum => rfl
  | equal t t' =>
      change t.realize _ = t'.realize _ ↔ t.realize _ = t'.realize _
      rw [ht t xs (fun i hi ↦ h i (Or.inl hi)),
        ht t' xs (fun i hi ↦ h i (Or.inr hi))]
  | rel R ts =>
      change Structure.RelMap R (fun j ↦ (ts j).realize (Sum.elim a xs)) ↔
        Structure.RelMap R (fun j ↦ (ts j).realize (Sum.elim a' xs))
      have he : (fun j ↦ (ts j).realize (Sum.elim a xs)) =
          (fun j ↦ (ts j).realize (Sum.elim a' xs)) := by
        funext j
        exact ht (ts j) xs (fun i hi ↦ h i (Set.mem_iUnion.mpr ⟨j, hi⟩))
      rw [he]
  | imp φ ψ ihφ ihψ =>
      exact imp_congr (ihφ xs (fun i hi ↦ h i (Or.inl hi)))
        (ihψ xs (fun i hi ↦ h i (Or.inr hi)))
  | all φ ih =>
      exact forall_congr' (fun z ↦ ih (Fin.snoc xs z) h)

end FirstOrder.Language.BoundedFormula
