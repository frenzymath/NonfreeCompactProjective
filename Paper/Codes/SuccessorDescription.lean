import Paper.Codes.Stage
import Paper.BooleanAlgebra.InsertionDenseTerm
import Paper.BooleanAlgebra.FiniteSumTerms
import Paper.BooleanAlgebra.RelabelEvaluation

/-!
# Existence of the finite successor descriptions

Source: Definitions 7.1 and 7.11, pp. 43 and 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w

/-- Every dense successor element has a finite description by the specified old and new inputs.

Source: Definitions 7.1 and 7.11, pp. 43 and 49–50.
Proof: the copied node generators have range exactly the insertion's specified generators,
by `generator_range` and `generators_eq`. Express the dense element as a Boolean term in
old dense inputs and labeled copied generators, using `booleanInsertion_dense_term`.
The finite-slot reduction separates old and new inputs. Replace the insertion's old dense
algebra by the chain's designated algebra using `oldDense_eq`, and transport the value
along the successor-stage equality. In a zero insertion the term uses an old input only;
empty generator families, repeated inputs, and constant expressions cause no exception.
-/
theorem StageCodeDescription.exists_value {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} (P : StageCodeParameters.{u, v, w} C J) (α : F.Index)
    (a : (C.stage (InsertionChainIndex.succ F α)).dense) :
    ∃ D : StageCodeDescription P α, D.value = a.val := by
  classical
  let step := C.successor α
  let p := step.parameters
  let gen : ℕ × P.Node α → F.G α :=
    fun q ↦ F.copyInclusion α q.1 (P.generator α q.2)
  have hg : Set.range gen = p.generators := by
    rw [show p.generators = F.GGenerators α from P.generators_eq α]
    ext x
    constructor
    · rintro ⟨⟨m, q⟩, rfl⟩
      exact ⟨(m, ⟨P.generator α q, P.generator_range α ▸ Set.mem_range_self q⟩), rfl⟩
    · rintro ⟨⟨m, q⟩, rfl⟩
      have hx : q.val ∈ Set.range (P.generator α) := by
        rw [P.generator_range α]
        exact q.property
      obtain ⟨n, hn⟩ := hx
      exact ⟨(m, n), congrArg (F.copyInclusion α m) hn⟩
  let aI : (booleanInsertion p).dense :=
    cast (congrArg (fun S : InsertionStage.{u} ↦ ↥S.dense) step.stage_eq) a
  obtain ⟨t, ht⟩ := booleanInsertion_dense_term p gen hg aI
  obtain ⟨r, s, old, new, q, hq⟩ := t.exists_finSum_relabel
  let D : StageCodeDescription P α :=
    { oldCount := r
      newCount := s
      term := q
      old := fun i ↦ ⟨(old i).val, by
        rw [← P.oldDense_eq α]
        exact (old i).property⟩
      label := fun j ↦ (new j).1
      copy := fun j ↦ (new j).2.1
      node := fun j ↦ (new j).2.2 }
  refine ⟨D, ?_⟩
  have ht' := congrArg (fun z ↦ z.eval
    (Sum.elim (fun z ↦ (booleanInsertion p).old z.val)
      (fun z ↦ (booleanInsertion p).old (p.pieces z.1) ⊓
        (booleanInsertion p).inserted (gen z.2)))) hq
  rw [BooleanTerm.eval_relabel] at ht'
  have hv : q.eval (Sum.elim
      (fun i ↦ (booleanInsertion p).old (old i).val)
      (fun j ↦ (booleanInsertion p).old (p.pieces (new j).1) ⊓
        (booleanInsertion p).inserted (gen (new j).2))) = aI.val := by
    have heq : (Sum.elim (fun z ↦ (booleanInsertion p).old z.val)
        (fun z ↦ (booleanInsertion p).old (p.pieces z.1) ⊓
          (booleanInsertion p).inserted (gen z.2))) ∘ Sum.map old new =
        Sum.elim (fun i ↦ (booleanInsertion p).old (old i).val)
          (fun j ↦ (booleanInsertion p).old (p.pieces (new j).1) ⊓
            (booleanInsertion p).inserted (gen (new j).2)) := by
      funext i
      cases i <;> rfl
    rw [heq] at ht'
    exact ht'.trans ht
  change step.stage_eq.symm ▸ q.eval (Sum.elim
      (fun i ↦ (booleanInsertion p).old (old i).val)
      (fun j ↦ (booleanInsertion p).old (p.pieces (new j).1) ⊓
        (booleanInsertion p).inserted (gen (new j).2))) = a.val
  have hcast : ∀ {S T : InsertionStage.{u}} (h : S = T) (b : S.dense),
      h.symm ▸ (cast (congrArg (fun R : InsertionStage.{u} ↦ ↥R.dense) h) b).val = b.val := by
    intro S T h b
    cases h
    rfl
  exact (congrArg (fun z ↦ Eq.rec (motive := fun S _ ↦ S.Carrier) z step.stage_eq.symm)
    hv).trans (hcast step.stage_eq a)

end Paper
