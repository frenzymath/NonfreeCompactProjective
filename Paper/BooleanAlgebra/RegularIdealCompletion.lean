import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.RegularIdealComplete
import Paper.BooleanAlgebra.RegularIdealPrincipal

/-!
# A Boolean completion carried by regular ideals

Source: Proposition 6.5, pp. 36–37 of `literature/nonfree_tree_algebra_lecture.pdf`.
The specified complete Boolean algebra of regular ideals has the dense principal-ideal embedding.
-/

universe u

namespace Paper

open Paper.BooleanAlgebra

/-- The regular-ideal model supplies a completion in the original universe.

Source: Proposition 6.5, p. 37, the paragraph beginning "To identify A inside this lattice".
Proof: Principal ideals are regular and preserve complements by the principal-annihilator
calculation. Intersections compute their meets. De Morgan gives their joins, and the bounds
are the zero and improper ideals. Principal ideals distinguish generators. A nonzero ideal
contains a nonzero element; its principal ideal is a positive embedded element below it.
Use the specified complete Boolean algebra structure on the same carrier.
-/
theorem regularIdeal_hasCompletion (A : Type u) [BooleanAlgebra A] :
    Nonempty (BooleanCompletionData.{u, u} A) := by
  classical
  obtain ⟨c, ho, hb, ht, hc, hi, _⟩ := RegularIdeal.exists_completeBooleanAlgebra A
  let : CompleteBooleanAlgebra (RegularIdeal A) := c
  let : PartialOrder (RegularIdeal A) := c.toPartialOrder
  have hle (I J : RegularIdeal A) : I ≤ J ↔ I.val ≤ J.val := by
    change @LE.le _ c.toPartialOrder.toLE I J ↔ _
    rw [ho]
    rfl
  let p : A → RegularIdeal A := RegularIdeal.principal
  have hp_inj : Function.Injective p := RegularIdeal.principal_injective
  have hpbot : p ⊥ = ⊥ := by
    apply Subtype.ext
    apply Order.Ideal.ext
    rw [hb]
    ext a
    change (a ≤ ⊥) ↔ a = ⊥
    exact le_bot_iff
  have hptop : p ⊤ = ⊤ := by
    apply Subtype.ext
    apply Order.Ideal.ext
    rw [ht]
    ext a
    change (a ≤ ⊤) ↔ True
    simp
  have hpcompl (a : A) : p aᶜ = (p a)ᶜ := by
    apply Subtype.ext
    apply Order.Ideal.ext
    rw [hc]
    change (Order.Ideal.principal aᶜ : Set A) =
      upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (Order.Ideal.principal a : Set A)
    rw [RegularIdeal.annihilator_principal]
  have hpinf (a b : A) : p (a ⊓ b) = p a ⊓ p b := by
    apply Subtype.ext
    apply Order.Ideal.ext
    rw [← sInf_pair (a := p a) (b := p b), hi]
    ext x
    simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff]
    change x ≤ a ⊓ b ↔ ∀ I : RegularIdeal A, I = p a ∨ I = p b → x ∈ I.val
    constructor
    · intro h I hI
      rcases hI with rfl | rfl
      · exact h.trans inf_le_left
      · exact h.trans inf_le_right
    · intro h
      exact le_inf (h _ (Or.inl rfl)) (h _ (Or.inr rfl))
  have hpsup (a b : A) : p (a ⊔ b) = p a ⊔ p b := by
    calc
      p (a ⊔ b) = p ((aᶜ ⊓ bᶜ)ᶜ) := by simp
      _ = (p (aᶜ ⊓ bᶜ))ᶜ := hpcompl _
      _ = ((p a)ᶜ ⊓ (p b)ᶜ)ᶜ := by rw [hpinf, hpcompl, hpcompl]
      _ = p a ⊔ p b := by simp
  let f : BoundedLatticeHom A (RegularIdeal A) :=
    { toFun := p
      map_sup' := hpsup
      map_inf' := hpinf
      map_top' := hptop
      map_bot' := hpbot }
  refine ⟨{
    Carrier := RegularIdeal A
    embedding := f
    embedding_injective := hp_inj
    orderDense := ?_ }⟩
  intro I hI
  have hex : ∃ a ∈ I.val, a ≠ ⊥ := by
    by_contra hn
    push Not at hn
    have hset : (I.val : Set A) = {⊥} := by
      ext a
      exact ⟨hn a, fun ha ↦ ha ▸ I.val.bot_mem⟩
    apply hI.ne'
    apply Subtype.ext
    exact Order.Ideal.ext (hset.trans hb.symm)
  obtain ⟨a, ha, ha0⟩ := hex
  refine ⟨p a, ⟨a, rfl⟩, ?_, (hle _ _).mpr ?_⟩
  · apply bot_lt_iff_ne_bot.mpr
    intro h
    exact ha0 (hp_inj (h.trans hpbot.symm))
  · exact Order.Ideal.principal_le_iff.mpr ha

end Paper
