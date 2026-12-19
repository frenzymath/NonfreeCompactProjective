import Paper.BooleanAlgebra.DirectedQuotientExtension

/-!
# Quotients on a directed diagram with different carriers

Source: the limit-stage paragraph of Theorem 8.2, printed p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v w z

namespace Paper.BooleanAlgebra

/-- Compatible quotients on a directed system extend to any algebra receiving a compatible
cone of injective Boolean maps from that system.

Source: the limit-stage paragraph of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: replace each stage by its image in the ambient algebra. Injectivity transports the
quotient to that image. Compatibility of the cone makes these images directed. To compare
the transported quotients on any inclusion of images, represent an element in both stages
and pass to a common upper stage. Injectivity of its cone map identifies the two transition
images, and compatibility of the old quotients identifies their values. Apply the directed
subalgebra extension theorem and evaluate on each stage representative. Only the target
needs completeness; neither the ambient algebra nor the stages need ccc or nontriviality.
Repeated images and additional inclusions between unordered indices cause no difficulty. -/
theorem exists_extension_of_directed_diagram {ι : Type u} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] (A : ι → Type v) [∀ i, BooleanAlgebra (A i)]
    {C : Type w} [BooleanAlgebra C] {Q : Type z} [CompleteBooleanAlgebra Q]
    (f : ∀ i j, i ≤ j → BoundedLatticeHom (A i) (A j))
    (j : ∀ i, BoundedLatticeHom (A i) C)
    (hinj : ∀ i, Function.Injective (j i))
    (hj : ∀ i k h, (j k).comp (f i k h) = j i)
    (q : ∀ i, BoundedLatticeHom (A i) Q)
    (hq : ∀ i k h, (q k).comp (f i k h) = q i) :
    ∃ r : BoundedLatticeHom C Q, ∀ i, r.comp (j i) = q i := by
  classical
  let image (i : ι) : BooleanSubalgebra C :=
    { carrier := Set.range (j i)
      bot_mem' := ⟨⊥, map_bot (j i)⟩
      compl_mem' := by
        rintro x ⟨a, rfl⟩
        exact ⟨aᶜ, map_compl' (j i) a⟩
      supClosed' := by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        exact ⟨a ⊔ b, map_sup (j i) a b⟩
      infClosed' := by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        exact ⟨a ⊓ b, map_inf (j i) a b⟩ }
  let preimage (i : ι) (x : image i) : A i := x.property.choose
  have hpreimage (i : ι) (x : image i) : j i (preimage i x) = x :=
    x.property.choose_spec
  let inverse (i : ι) : BoundedLatticeHom (image i) (A i) :=
    { toFun := preimage i
      map_bot' := hinj i (by rw [hpreimage, map_bot]; rfl)
      map_top' := hinj i (by rw [hpreimage, map_top]; rfl)
      map_sup' := fun x y ↦ hinj i (by rw [hpreimage, map_sup, hpreimage, hpreimage]; rfl)
      map_inf' := fun x y ↦ hinj i (by rw [hpreimage, map_inf, hpreimage, hpreimage]; rfl) }
  let qi (i : ι) := (q i).comp (inverse i)
  have hmono {i k : ι} (h : i ≤ k) : image i ≤ image k := by
    rintro x ⟨a, rfl⟩
    exact ⟨f i k h a, DFunLike.congr_fun (hj i k h) a⟩
  have hdir : Directed (· ≤ ·) image := by
    intro i k
    obtain ⟨l, hil, hkl⟩ := exists_ge_ge i k
    exact ⟨l, hmono hil, hmono hkl⟩
  have hqi (i k : ι) (h : image i ≤ image k) :
      (qi k).comp (BooleanSubalgebra.inclusion h) = qi i := by
    ext x
    obtain ⟨l, hil, hkl⟩ := exists_ge_ge i k
    have heq : f i l hil (preimage i x) =
        f k l hkl (preimage k (BooleanSubalgebra.inclusion h x)) := by
      apply hinj l
      calc
        j l (f i l hil (preimage i x)) = j i (preimage i x) :=
          DFunLike.congr_fun (hj i l hil) _
        _ = (x : C) := hpreimage i x
        _ = j k (preimage k (BooleanSubalgebra.inclusion h x)) :=
          (hpreimage k (BooleanSubalgebra.inclusion h x)).symm
        _ = j l (f k l hkl (preimage k (BooleanSubalgebra.inclusion h x))) :=
          (DFunLike.congr_fun (hj k l hkl) _).symm
    change q k (preimage k (BooleanSubalgebra.inclusion h x)) = q i (preimage i x)
    calc
      _ = q l (f k l hkl (preimage k (BooleanSubalgebra.inclusion h x))) :=
        (DFunLike.congr_fun (hq k l hkl) _).symm
      _ = q l (f i l hil (preimage i x)) := congrArg (q l) heq.symm
      _ = _ := DFunLike.congr_fun (hq i l hil) _
  obtain ⟨r, hr⟩ := exists_extension_of_directed_subalgebras image hdir qi hqi
  refine ⟨r, ?_⟩
  intro i
  ext a
  have ha : preimage i (⟨j i a, ⟨a, rfl⟩⟩ : image i) = a :=
    hinj i (hpreimage i _)
  exact (hr i ⟨j i a, ⟨a, rfl⟩⟩).trans (congrArg (q i) ha)

end Paper.BooleanAlgebra
