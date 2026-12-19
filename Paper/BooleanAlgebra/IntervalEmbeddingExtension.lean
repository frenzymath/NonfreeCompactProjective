import Paper.BooleanAlgebra.IntervalSplit
import Paper.BooleanAlgebra.TwoValuedPoints

/-!
# Extending an interval embedding to a larger unit

Source: the last paragraph of the proof of Lemma 8.4, p. 59 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- Positive meets with an algebra homomorphism produce a unital embedding into any
larger interval.

Source: Lemma 8.4, p. 59. Project the homomorphism to the interval below `h`. It has
zero kernel by the positive-meet assumption and is injective by applying this to the
two relative differences of elements with equal images. Choose a two-valued point
of the nontrivial source. Use it as a second coordinate on `x ⊓ hᶜ` and combine the
two coordinates by the disjoint-interval decomposition. The first coordinate retains
injectivity, while the two units join to precisely `x`. -/
theorem exists_embedding_interval_of_nonzero_meets
    {A B : Type*} [BooleanAlgebra A] [Nontrivial A] [BooleanAlgebra B]
    (g : BoundedLatticeHom A B) (h x : B) (hhx : h ≤ x)
    (hpos : ∀ a : A, a ≠ ⊥ → h ⊓ g a ≠ ⊥) :
    ∃ f : BoundedLatticeHom A (BooleanInterval x), Function.Injective f := by
  classical
  let f : BoundedLatticeHom A (BooleanInterval h) :=
    { toFun := fun a ↦ ⟨h ⊓ g a, inf_le_left⟩
      map_sup' := fun a b ↦ Subtype.ext (by simp [map_sup, inf_sup_left])
      map_inf' := fun a b ↦ Subtype.ext (by simp [map_inf, inf_left_comm, inf_assoc])
      map_top' := Subtype.ext (by simp)
      map_bot' := Subtype.ext (by simp) }
  have hker : ∀ a : A, f a = ⊥ → a = ⊥ := by
    intro a ha
    by_contra hne
    exact hpos a hne (congrArg (fun z : BooleanInterval h ↦ (z : B)) ha)
  have hfinj : Function.Injective f := by
    intro a b hab
    apply le_antisymm
    · apply sdiff_eq_bot_iff.mp
      apply hker
      rw [map_sdiff', hab, sdiff_self]
    · apply sdiff_eq_bot_iff.mp
      apply hker
      rw [map_sdiff', hab, sdiff_self]
  obtain ⟨epsilon, _⟩ := (twoValuedPoints A).2.2 ⊤ top_ne_bot
  let c := x ⊓ hᶜ
  let k : BoundedLatticeHom Bool (BooleanInterval c) :=
    { toFun := fun q ↦ if q then ⊤ else ⊥
      map_sup' := by intro a b; cases a <;> cases b <;> simp
      map_inf' := by intro a b; cases a <;> cases b <;> simp
      map_top' := rfl
      map_bot' := rfl }
  let d := k.comp epsilon
  let pair : BoundedLatticeHom A (BooleanInterval h × BooleanInterval c) :=
    { toFun := fun a ↦ (f a, d a)
      map_sup' := fun a b ↦ Prod.ext (map_sup f a b) (map_sup d a b)
      map_inf' := fun a b ↦ Prod.ext (map_inf f a b) (map_inf d a b)
      map_top' := Prod.ext (map_top f) (map_top d)
      map_bot' := Prod.ext (map_bot f) (map_bot d) }
  have hhc : h ⊓ c = ⊥ := by
    calc
      h ⊓ c = (h ⊓ hᶜ) ⊓ x := by dsimp [c]; ac_rfl
      _ = ⊥ := by rw [inf_compl_eq_bot, bot_inf_eq]
  have hun : h ⊔ c = x := by
    dsimp [c]
    rw [sup_inf_left, sup_eq_right.mpr hhx, sup_compl_eq_top, inf_top_eq]
  obtain ⟨e, _, _⟩ := BooleanAlgebra.interval_split h c hhc
  have hpair : Function.Injective pair := by
    intro a b hab
    exact hfinj (congrArg Prod.fst hab)
  rw [← hun]
  let back : BoundedLatticeHom (BooleanInterval h × BooleanInterval c)
      (BooleanInterval (h ⊔ c)) := e.symm
  refine ⟨back.comp pair, ?_⟩
  intro a b hab
  exact hpair (e.symm.injective hab)

end Paper
