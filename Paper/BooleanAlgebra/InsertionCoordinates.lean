import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.CompletionExtension
import Paper.BooleanAlgebra.FactorRegularity
import Paper.BooleanAlgebra.IntervalSplit

/-!
# Coordinates of one positive insertion

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 7.1, p. 43,
and Proposition 7.3, "The complete algebras", p. 44.

The positive insertion carrier already has its coordinatewise complete Boolean
algebra structure. This module states the properties of its specified old map
and inserted-factor map. The interval isomorphisms name the actual coordinate
projections, and the complementary isomorphism identifies the specified old
embedding with its inverse.
-/

universe u

namespace Paper

/-- Coordinate structure and completeness of the old embedding in a positive
insertion.

Source: Definition 7.1 and Proposition 7.3, "The complete algebras", pp. 43--44
of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Write `K = (C ↾ b) * G` and let `D` be its chosen completion. Both
coproduct factors are nontrivial: `b > 0` separates bottom and top of `C ↾ b`,
and `G` is nontrivial by hypothesis. The rectangle test (Lemma 2.17) therefore
makes both factor maps injective. The old-factor map is regular by Lemma 6.6.
The interval `C ↾ b` is complete, since the ambient supremum of a set below
`b` is still below `b`. Regard this interval as its own completion, with the
identity dense embedding. Lemma 6.12 extends the old-factor map to a
join-preserving embedding into `D`; its commuting equation says that this
extension is precisely the old-factor map followed by the completion embedding.

The map `c ↦ (c ∧ bᶜ, c ∧ b)` is an order isomorphism from `C` to
`(C ↾ bᶜ) × (C ↾ b)`: the inverse joins the two coordinates, and the inverse
identities follow from disjointness and `bᶜ ∨ b = 1`. Composing this map with
the identity on the first coordinate and the preceding embedding on the second
gives the specified old map. It is injective and preserves every supremum,
because both the product order and its suprema are coordinatewise.

The images of `b` and `bᶜ` are `(0, 1)` and `(1, 0)`, by the bottom and top
laws of the factor and completion homomorphisms. An element below `(0, 1)`
has first coordinate zero, so second projection is an order isomorphism onto
`D`, with inverse `d ↦ (0, d)`. An element below `(1, 0)` has second coordinate
zero, so first projection is an order isomorphism onto `C ↾ bᶜ`, with inverse
`c ↦ (c, 0)`. If `c ≤ bᶜ`, then `c ∧ b = 0` and `c ∧ bᶜ = c`; consequently
this latter inverse is exactly the specified old map on that interval.
Finally, compose the canonical `G`-factor map with the completion embedding
and `d ↦ (0, d)`. Its values lie below the image of `b`; as a map into this
relative interval it preserves both bounds and the finite lattice operations.
Both maps in the second coordinate are injective, so the resulting bounded
lattice homomorphism is injective and has the specified inserted-factor values.

The case `b = ⊤` is included: the complementary interval is then the
one-element Boolean algebra. No ccc, Knaster, or dense-subalgebra hypothesis
is used in these coordinate assertions.
-/
theorem positiveInsertion_coordinates {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] [Nontrivial G]
    (b : C) (hb : ⊥ < b) :
    let old := positiveInsertionOldHom C G b
    BooleanAlgebra.IsJoinPreservingEmbedding old ∧
      old b = (⊥, ⊤) ∧
      old bᶜ = (⊤, ⊥) ∧
      (∃ e : BooleanInterval (old b) ≃o (insertionCompletion C G b).Carrier,
        ∀ x, e x = x.val.2) ∧
      (∃ e : BooleanInterval (old bᶜ) ≃o BooleanInterval bᶜ,
        (∀ x, e x = x.val.1) ∧
        ∀ c : BooleanInterval bᶜ, (e.symm c).val = old (c : C)) ∧
      (∃ j : BoundedLatticeHom G (BooleanInterval (old b)),
        Function.Injective j ∧
        ∀ g : G, (j g).val = positiveInsertionInserted C G b g) := by
  classical
  dsimp
  let A : Type u := BooleanInterval b
  let K := insertionCoproduct C G b
  let D := insertionCompletion C G b
  let ca : BooleanCompletionData A :=
    { Carrier := A
      completeBooleanAlgebra := inferInstance
      embedding := BoundedLatticeHom.id A
      embedding_injective := Function.injective_id
      orderDense := by
        intro x hx
        exact ⟨x, ⟨x, rfl⟩, hx, le_rfl⟩ }
  have hA : Nontrivial A := by
    exact ⟨⟨(⊥ : C), hb.le⟩, ⟨(b : C), le_rfl⟩, by
      intro h
      have : (⊥ : C) = b := congrArg (fun x : A => (x : C)) h
      exact (ne_of_lt hb) this⟩
  let B : Bool → Type u := fun i ↦ match i with
    | false => A
    | true => G
  have hreg : BooleanAlgebra.IsRegularEmbedding (K.inclusion false) := by
    let : ∀ i, BooleanAlgebra (B i) := by intro i; cases i <;> infer_instance
    let : Nontrivial A := hA
    simpa [K, B, insertionCoproduct, insertionFactor] using
      (BooleanAlgebra.regular_factor_embedding (A := A) (G := G) K)
  let : ∀ i, BooleanAlgebra (B i) := by intro i; cases i <;> infer_instance
  let : Nontrivial A := hA
  have hext :=
    (BooleanAlgebra.regularEmbedding_completionExtension.{u,u,u,u,u,u,u,u}
      (A := A) (B := K.Carrier) (K.inclusion false) hreg).1 ca D
  obtain ⟨F, hF, hFu⟩ := hext
  let oldHom : BoundedLatticeHom C (BooleanInterval bᶜ × D.Carrier) :=
    { toFun := fun c =>
        (⟨c ⊓ bᶜ, inf_le_right⟩, F ⟨c ⊓ b, inf_le_right⟩)
      map_sup' := by
        intro c d
        apply Prod.ext
        · apply Subtype.ext
          exact inf_sup_right c d bᶜ
        · change F ⟨(c ⊔ d) ⊓ b, inf_le_right⟩ =
            F ⟨c ⊓ b, inf_le_right⟩ ⊔ F ⟨d ⊓ b, inf_le_right⟩
          have hs : (⟨(c ⊔ d) ⊓ b, inf_le_right⟩ : A) =
              (⟨c ⊓ b, inf_le_right⟩ : A) ⊔ ⟨d ⊓ b, inf_le_right⟩ := by
            apply Subtype.ext
            exact inf_sup_right c d b
          rw [hs, map_sup]
      map_inf' := by
        intro c d
        apply Prod.ext
        · apply Subtype.ext
          change (c ⊓ d) ⊓ bᶜ = (c ⊓ bᶜ) ⊓ (d ⊓ bᶜ)
          simp only [inf_assoc, inf_left_comm, inf_idem]
        · change F ⟨(c ⊓ d) ⊓ b, inf_le_right⟩ =
            F ⟨c ⊓ b, inf_le_right⟩ ⊓ F ⟨d ⊓ b, inf_le_right⟩
          have hs : (⟨(c ⊓ d) ⊓ b, inf_le_right⟩ : A) =
              (⟨c ⊓ b, inf_le_right⟩ : A) ⊓ ⟨d ⊓ b, inf_le_right⟩ := by
            apply Subtype.ext
            change (c ⊓ d) ⊓ b = (c ⊓ b) ⊓ (d ⊓ b)
            simp only [inf_assoc, inf_left_comm, inf_idem]
          rw [hs, map_inf]
      map_top' := by
        apply Prod.ext
        · apply Subtype.ext
          simp
        · change F ⟨(⊤ : C) ⊓ b, inf_le_right⟩ = ⊤
          have hs : (⟨(⊤ : C) ⊓ b, inf_le_right⟩ : A) = ⊤ := by
            apply Subtype.ext
            simp
          rw [hs, map_top]
      map_bot' := by
        apply Prod.ext
        · apply Subtype.ext
          simp
        · change F ⟨(⊥ : C) ⊓ b, inf_le_right⟩ = ⊥
          have hs : (⟨(⊥ : C) ⊓ b, inf_le_right⟩ : A) = ⊥ := by
            apply Subtype.ext
            simp
          rw [hs, map_bot] }
  have hcomm (a : A) : F a = D.embedding (K.inclusion false a) := by
    have h := hF.2 a
    simpa [ca] using h
  have hold : positiveInsertionOldHom C G b = oldHom := by
    apply BoundedLatticeHom.ext
    intro c
    change ((⟨c ⊓ bᶜ, inf_le_right⟩ : BooleanInterval bᶜ),
      D.embedding (K.inclusion false (⟨c ⊓ b, inf_le_right⟩ : A))) =
      ((⟨c ⊓ bᶜ, inf_le_right⟩ : BooleanInterval bᶜ),
        F (⟨c ⊓ b, inf_le_right⟩ : A))
    rw [hcomm]
  obtain ⟨split, hsplit, _⟩ :=
    BooleanAlgebra.interval_split bᶜ b (compl_inf_self b)
  let toTop : C ≃o BooleanInterval (bᶜ ⊔ b) :=
    { toFun := fun c => ⟨c, by simp⟩
      invFun := fun c => c.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let decomp : C ≃o BooleanInterval bᶜ × A := toTop.trans split
  have hdecomp (c : C) :
      decomp c = (⟨c ⊓ bᶜ, inf_le_right⟩, ⟨c ⊓ b, inf_le_right⟩) :=
    hsplit (toTop c)
  have hdecompSup (S : Set C) :
      decomp (sSup S) = sSup (decomp '' S) := by
    rw [sSup_image]
    exact decomp.map_sSup S
  let pmap : BoundedLatticeHom (BooleanInterval bᶜ × A)
      (BooleanInterval bᶜ × D.Carrier) :=
    { toFun := fun x => (x.1, F x.2)
      map_sup' := by intro x y; exact Prod.ext rfl (map_sup F _ _)
      map_inf' := by intro x y; exact Prod.ext rfl (map_inf F _ _)
      map_top' := Prod.ext rfl (map_top F)
      map_bot' := Prod.ext rfl (map_bot F) }
  have hpmapSup (T : Set (BooleanInterval bᶜ × A)) :
      pmap (sSup T) = sSup (pmap '' T) := by
    apply Prod.ext
    · rw [Prod.fst_sSup]
      have hi : Prod.fst '' (pmap '' T) = Prod.fst '' T := by
        ext x
        constructor
        · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨pmap y, ⟨y, hy, rfl⟩, rfl⟩
      rw [hi]
      rfl
    · rw [Prod.snd_sSup]
      have hi : Prod.snd '' (pmap '' T) = F '' (Prod.snd '' T) := by
        ext x
        constructor
        · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y.2, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨g, hg, hx⟩
          rcases hg with ⟨z, hz, hzg⟩
          let w : BooleanInterval bᶜ × D.Carrier := (z.1, F g)
          refine ⟨w, ⟨z, hz, ?_⟩, ?_⟩
          · apply Prod.ext
            · rfl
            · exact congrArg F hzg
          · dsimp [w, pmap]
            exact hx
      rw [hi]
      exact hF.1.2 _
  have holdCoord (c : C) : oldHom c = pmap (decomp c) := by
    rw [hdecomp]
    rfl
  have oldInj : Function.Injective oldHom := by
    intro c d h
    apply decomp.injective
    have hpmapInj : Function.Injective pmap := by
      intro x y hxy
      apply Prod.ext
      · exact congrArg (fun z : BooleanInterval bᶜ × D.Carrier => z.1) hxy
      · apply hF.1.1
        exact congrArg Prod.snd hxy
    apply hpmapInj
    simpa only [← holdCoord] using h
  have holdSup (S : Set C) : oldHom (sSup S) = sSup (oldHom '' S) := by
    rw [holdCoord, hdecompSup, hpmapSup]
    have hi : pmap '' (decomp '' S) = oldHom '' S := by
      ext x
      constructor
      · rintro ⟨z, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨c, hc, holdCoord c⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨decomp c, ⟨c, hc, rfl⟩, (holdCoord c).symm⟩
    rw [hi]
  have holdJPE : BooleanAlgebra.IsJoinPreservingEmbedding oldHom :=
    ⟨oldInj, holdSup⟩
  have hbimg : oldHom b = (⊥, ⊤) := by
    apply Prod.ext
    · change (⟨b ⊓ bᶜ, inf_le_right⟩ : BooleanInterval bᶜ) = ⊥
      apply Subtype.ext
      simp
    · change F (⟨b ⊓ b, inf_le_right⟩ : A) = ⊤
      have hs : (⟨b ⊓ b, inf_le_right⟩ : A) = ⊤ := by
        apply Subtype.ext
        simp
      rw [hs, map_top]
  have hbcimg : oldHom bᶜ = (⊤, ⊥) := by
    apply Prod.ext
    · change (⟨bᶜ ⊓ bᶜ, inf_le_right⟩ : BooleanInterval bᶜ) = ⊤
      apply Subtype.ext
      simp
    · change F (⟨bᶜ ⊓ b, inf_le_right⟩ : A) = ⊥
      have hs : (⟨bᶜ ⊓ b, inf_le_right⟩ : A) = ⊥ := by
        apply Subtype.ext
        simp
      rw [hs, map_bot]
  let eRight : BooleanInterval (oldHom b) ≃o D.Carrier :=
    { toFun := fun x => x.val.2
      invFun := fun d =>
        ⟨(⊥, d), by rw [hbimg]; exact ⟨le_rfl, le_top⟩⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · have hbot : (oldHom b).1 = (⊥ : BooleanInterval bᶜ) := congrArg Prod.fst hbimg
          have hx := x.property.1
          rw [hbot] at hx
          exact (le_bot_iff.mp hx).symm
        · rfl
      right_inv := by intro d; rfl
      map_rel_iff' := by
        intro x y
        constructor
        · intro h
          have hbot : (oldHom b).1 = (⊥ : BooleanInterval bᶜ) := congrArg Prod.fst hbimg
          have hx := x.property.1
          have hy := y.property.1
          rw [hbot] at hx hy
          have hx0 : x.val.1 = ⊥ := le_bot_iff.mp hx
          have hy0 : y.val.1 = ⊥ := le_bot_iff.mp hy
          exact ⟨by rw [hx0, hy0], h⟩
        · intro h
          exact h.2 }
  have heRight_val (x : BooleanInterval (oldHom b)) : eRight x = x.val.2 := rfl
  let eLeft : BooleanInterval (oldHom bᶜ) ≃o BooleanInterval bᶜ :=
    { toFun := fun x => ⟨x.val.1, x.val.1.property⟩
      invFun := fun c =>
        ⟨(c, ⊥), by rw [hbcimg]; exact ⟨le_top, le_rfl⟩⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have hbot : (oldHom bᶜ).2 = (⊥ : D.Carrier) := congrArg Prod.snd hbcimg
          have hx := x.property.2
          rw [hbot] at hx
          exact (le_bot_iff.mp hx).symm
      right_inv := by intro c; rfl
      map_rel_iff' := by
        intro x y
        constructor
        · intro h
          exact ⟨h, by
            have hbot : (oldHom bᶜ).2 = (⊥ : D.Carrier) := congrArg Prod.snd hbcimg
            have hx := x.property.2
            have hy := y.property.2
            rw [hbot] at hx hy
            have hx0 : x.val.2 = ⊥ := le_bot_iff.mp hx
            have hy0 : y.val.2 = ⊥ := le_bot_iff.mp hy
            rw [hx0, hy0]⟩
        · intro h
          exact h.1 }
  have hleft_val (x : BooleanInterval (oldHom bᶜ)) :
      eLeft x = x.val.1 := rfl
  have hcb (c : BooleanInterval bᶜ) : (c : C) ⊓ b = ⊥ := by
    apply le_antisymm
    · calc
        (c : C) ⊓ b ≤ bᶜ ⊓ b := inf_le_inf_right b c.property
        _ = ⊥ := compl_inf_self b
    · exact bot_le
  have hleft_inv (c : BooleanInterval bᶜ) :
      (eLeft.symm c).val = oldHom (c : C) := by
    apply Prod.ext
    · apply Subtype.ext
      change (c : C) = (c : C) ⊓ bᶜ
      exact (inf_eq_left.mpr c.property).symm
    · change (⊥ : D.Carrier) = F (⟨(c : C) ⊓ b, inf_le_right⟩ : A)
      have hs : (⟨(c : C) ⊓ b, inf_le_right⟩ : A) = ⊥ := by
        apply Subtype.ext
        exact hcb c
      rw [hs, map_bot]
  let : ∀ i, Nontrivial (insertionFactor C G b i) := by
    intro i
    cases i
    · exact hA
    · exact inferInstance
  have hrect := rectangleTest K.inclusion K.isCoproduct
  have hKinj : Function.Injective (K.inclusion true) := hrect.2.1 true
  let j : BoundedLatticeHom G (BooleanInterval (oldHom b)) :=
    { toFun := fun g =>
        ⟨positiveInsertionInserted C G b g, by
          rw [hbimg]
          exact ⟨le_rfl, le_top⟩⟩
      map_sup' := by
        intro g h
        apply Subtype.ext
        simp [positiveInsertionInserted]
      map_inf' := by
        intro g h
        apply Subtype.ext
        simp [positiveInsertionInserted]
      map_top' := by
        apply Subtype.ext
        simp [positiveInsertionInserted, hbimg]
      map_bot' := by
        apply Subtype.ext
        change ((⊥ : BooleanInterval bᶜ),
            D.embedding (K.inclusion true (⊥ : G))) =
          ((⊥ : BooleanInterval bᶜ), (⊥ : D.Carrier))
        apply Prod.ext
        · rfl
        · rw [map_bot, map_bot] }
  have hjinj : Function.Injective j := by
    intro g h e
    have es := congrArg (fun z : BooleanInterval (oldHom b) => z.val.2) e
    apply hKinj
    apply D.embedding_injective
    simpa [j, positiveInsertionInserted] using es
  rw [hold]
  refine ⟨holdJPE, hbimg, hbcimg, ?_, ?_, ?_⟩
  · exact ⟨eRight, heRight_val⟩
  · exact ⟨eLeft, hleft_val, hleft_inv⟩
  · refine ⟨j, hjinj, ?_⟩
    intro g
    rfl


end Paper
