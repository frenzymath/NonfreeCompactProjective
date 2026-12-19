import Paper.Topology.StoneRecovery
import Paper.Topology.StoneMaps
import Paper.BooleanAlgebra.Interval

/-!
# Interval algebras and clopen subspaces

Source: Proposition 9.2, pp. 63–64 of `literature/nonfree_tree_algebra_lecture.pdf`.
Restriction of the Boolean representation identifies the interval below `b` with
the clopens of `[b]`. Applying point evaluation and the correspondence on maps gives
the homeomorphism from its Stone space onto `[b]`.
-/

open Set TopologicalSpace Topology
open scoped Topology

namespace Paper.Stone

variable {B : Type*} [BooleanAlgebra B]

/-- The Boolean representation restricted to an interval (Proposition 9.2). -/
def intervalHom (b : B) : BoundedLatticeHom (BooleanInterval b) (Clopens (basic b)) where
  toFun a := ⟨Subtype.val ⁻¹' basic (a : B),
    (isClopen_basic (a : B)).preimage continuous_subtype_val⟩
  map_bot' := by
    apply Clopens.ext
    change Subtype.val ⁻¹' basic (⊥ : B) = ∅
    simp
  map_top' := by
    apply Clopens.ext
    ext U
    change (b ∈ U.val.val) ↔ True
    exact iff_true_intro U.property
  map_inf' a c := by
    apply Clopens.ext
    change Subtype.val ⁻¹' basic ((a : B) ⊓ (c : B)) =
      (Subtype.val ⁻¹' basic (a : B)) ∩ (Subtype.val ⁻¹' basic (c : B))
    rw [basic_inf, preimage_inter]
  map_sup' a c := by
    apply Clopens.ext
    change Subtype.val ⁻¹' basic ((a : B) ⊔ (c : B)) =
      (Subtype.val ⁻¹' basic (a : B)) ∪ (Subtype.val ⁻¹' basic (c : B))
    rw [basic_sup, preimage_union]

/-- Restricting to `[b]` still reflects order for elements below `b` (Proposition 9.2). -/
theorem intervalHom_le_iff (b : B) (a c : BooleanInterval b) :
    intervalHom b a ≤ intervalHom b c ↔ a ≤ c := by
  constructor
  · intro h
    change (a : B) ≤ (c : B)
    apply (basic_subset_iff _ _).mp
    intro U hU
    have hUb := (basic_subset_iff (a : B) b).mpr a.property hU
    exact h (show (⟨U, hUb⟩ : basic b) ∈ intervalHom b a from hU)
  · intro h U hU
    exact Order.PFilter.mem_of_le h hU

/-- Every relative clopen is represented by an element below `b` (Proposition 9.2).

Proof: inclusion of the clopen subspace `[b]` is both open and closed, so its image
of a relative clopen is ambient clopen. Represent it by `[a]`; containment in `[b]`
reflects to `a ≤ b`. Pulling back the image recovers the original relative clopen. -/
theorem intervalHom_surjective (b : B) : Function.Surjective (intervalHom b) := by
  intro c
  have hc : IsClopen (Subtype.val '' (c : Set (basic b)) : Set (Stone B)) :=
    ⟨(isClopen_basic b).isClosed.isClosedMap_subtype_val _ c.isClosed,
      (isClopen_basic b).isOpen.isOpenMap_subtype_val _ c.isOpen⟩
  obtain ⟨a, ha⟩ := basicHom_surjective (B := B) ⟨_, hc⟩
  have hae : basic a = Subtype.val '' (c : Set (basic b)) :=
    congrArg (fun d : Clopens (Stone B) ↦ (d : Set (Stone B))) ha
  have hab : a ≤ b := (basic_subset_iff a b).mp (by
    rw [hae]
    rintro _ ⟨U, _, rfl⟩
    exact U.property)
  refine ⟨⟨a, hab⟩, Clopens.ext ?_⟩
  change Subtype.val ⁻¹' basic a = _
  rw [hae, Set.preimage_image_eq _ Subtype.val_injective]

/-- The clopen algebra of `[b]` is the relative Boolean algebra below `b`
(Proposition 9.2). -/
noncomputable def intervalOrderIso (b : B) : BooleanInterval b ≃o Clopens (basic b) :=
  { Equiv.ofBijective (intervalHom b)
      ⟨fun a c h ↦ le_antisymm ((intervalHom_le_iff b a c).mp h.le)
        ((intervalHom_le_iff b c a).mp h.ge), intervalHom_surjective b⟩ with
    map_rel_iff' := intervalHom_le_iff b _ _ }

/-- The clopen subspace inherits compactness (Proposition 9.2). -/
instance instCompactSpaceBasic (b : B) : CompactSpace (basic b) :=
  isCompact_iff_compactSpace.mp (isClopen_basic b).isClosed.isCompact

/-- Evaluation identifies points of `[b]` with ultrafilters on its interval algebra
(Proposition 9.2). -/
noncomputable def intervalEvaluation (b : B) : C(basic b, Stone (BooleanInterval b)) :=
  (comapContinuous (intervalHom b)).comp
    ⟨evaluation, continuous_evaluation⟩

/-- The interval evaluation is the restriction of ultrafilter membership
(Proposition 9.2). -/
theorem mem_intervalEvaluation (b : B) (U : basic b) (a : BooleanInterval b) :
    a ∈ (intervalEvaluation b U).val ↔ (a : B) ∈ U.val.val := by
  change a ∈ (comap (intervalHom b) (evaluation U)).val ↔ _
  rw [mem_comap, mem_evaluation]
  rfl

/-- The interval evaluation is a homeomorphism (Proposition 9.2). -/
noncomputable def intervalEvaluationHomeomorph (b : B) :
    basic b ≃ₜ Stone (BooleanInterval b) := by
  have hi : Function.Injective (comap (intervalHom b)) :=
    ((surjective_iff_isClosedEmbedding_comap (intervalHom b)).mp
      (intervalHom_surjective b)).injective
  have hs : Function.Surjective (comap (intervalHom b)) :=
    (injective_iff_surjective_comap (intervalHom b)).mp
      (fun a c h ↦ le_antisymm ((intervalHom_le_iff b a c).mp h.le)
        ((intervalHom_le_iff b c a).mp h.ge))
  exact ((intervalEvaluation b).continuous.isClosedEmbedding
    (hi.comp evaluation_injective)).isEmbedding.toHomeomorphOfSurjective
      (hs.comp evaluation_surjective)

/-- The interval correspondence in Proposition 9.2, pp. 63–64 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: a relative clopen of the clopen subspace `[b]` is ambient clopen and hence `[a]`.
Its containment in `[b]` is equivalent to `a ≤ b`; this identifies its clopen algebra
with the interval below `b`. Evaluation on `[b]`, followed by pullback along this
isomorphism, is a continuous bijection onto the interval's ultrafilter space. Its
inverse homeomorphism has the displayed membership property. -/
theorem intervalCorrespondence (b : B) :
    (∃ e : BooleanInterval b ≃o Clopens (basic b),
      ∀ (a : BooleanInterval b) (U : basic b), U ∈ e a ↔ (a : B) ∈ U.val.val) ∧
    (∃ e : Stone (BooleanInterval b) ≃ₜ basic b,
      ∀ (U : Stone (BooleanInterval b)) (a : BooleanInterval b),
        a ∈ U.val ↔ (a : B) ∈ (e U).val.val) := by
  refine ⟨⟨intervalOrderIso b, fun _ _ ↦ Iff.rfl⟩,
    ⟨(intervalEvaluationHomeomorph b).symm, ?_⟩⟩
  intro U a
  have h := mem_intervalEvaluation b ((intervalEvaluationHomeomorph b).symm U) a
  change a ∈ ((intervalEvaluationHomeomorph b)
    ((intervalEvaluationHomeomorph b).symm U)).val ↔ _ at h
  simpa only [Homeomorph.apply_symm_apply] using h

end Paper.Stone
