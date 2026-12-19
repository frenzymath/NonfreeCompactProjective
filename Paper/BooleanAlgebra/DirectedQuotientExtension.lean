import Paper.BooleanAlgebra.Sikorski

/-!
# Extending compatible maps on a directed union

Source: the limit-stage paragraph of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v w

namespace Paper.BooleanAlgebra

/-- Compatible Boolean homomorphisms on a nonempty directed family of subalgebras extend
simultaneously to the ambient algebra when the codomain is complete.

Source: the limit-stage paragraph in the proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The union is a Boolean subalgebra, since two elements lie in a common member of the
directed family. Choose a representative subalgebra for each union element and use its map.
Two representatives give the same answer: include both in a common larger member and use
compatibility. For the same reason binary operations can be computed in any common member,
and bottom and top can be computed in a fixed member. This gives a bounded lattice
homomorphism on the union. Apply Sikorski's extension theorem to this subalgebra.
-/
theorem exists_extension_of_directed_subalgebras {ι : Type u} [Nonempty ι]
    {C : Type v} [BooleanAlgebra C] {Q : Type w} [CompleteBooleanAlgebra Q]
    (A : ι → BooleanSubalgebra C) (hdir : Directed (· ≤ ·) A)
    (q : ∀ i, BoundedLatticeHom (A i) Q)
    (hq : ∀ i j (h : A i ≤ A j), (q j).comp (BooleanSubalgebra.inclusion h) = q i) :
    ∃ f : BoundedLatticeHom C Q, ∀ i (x : A i), f x = q i x := by
  classical
  let L : BooleanSubalgebra C :=
    { carrier := {x | ∃ i, x ∈ A i}
      bot_mem' := ⟨Classical.arbitrary ι, BooleanSubalgebra.bot_mem⟩
      compl_mem' := by
        rintro x ⟨i, hi⟩
        exact ⟨i, BooleanSubalgebra.compl_mem hi⟩
      supClosed' := by
        rintro x ⟨i, hi⟩ y ⟨j, hj⟩
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact ⟨k, BooleanSubalgebra.sup_mem (hik hi) (hjk hj)⟩
      infClosed' := by
        rintro x ⟨i, hi⟩ y ⟨j, hj⟩
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact ⟨k, BooleanSubalgebra.inf_mem (hik hi) (hjk hj)⟩ }
  let index (x : L) : ι := x.property.choose
  have hindex (x : L) : (x : C) ∈ A (index x) := x.property.choose_spec
  let value (x : L) : Q := q (index x) ⟨x, hindex x⟩
  have hvalue (x : L) (i : ι) (hi : (x : C) ∈ A i) :
      value x = q i ⟨x, hi⟩ := by
    obtain ⟨k, hik, hjk⟩ := hdir (index x) i
    calc
      value x = q k (BooleanSubalgebra.inclusion hik ⟨x, hindex x⟩) :=
        (DFunLike.congr_fun (hq (index x) k hik) ⟨x, hindex x⟩).symm
      _ = q k (BooleanSubalgebra.inclusion hjk ⟨x, hi⟩) := rfl
      _ = q i ⟨x, hi⟩ := DFunLike.congr_fun (hq i k hjk) ⟨x, hi⟩
  let fL : BoundedLatticeHom L Q :=
    { toFun := value
      map_bot' := by
        rw [hvalue (⊥ : L) (Classical.arbitrary ι) BooleanSubalgebra.bot_mem]
        exact map_bot (q (Classical.arbitrary ι))
      map_top' := by
        rw [hvalue (⊤ : L) (Classical.arbitrary ι) BooleanSubalgebra.top_mem]
        exact map_top (q (Classical.arbitrary ι))
      map_sup' := by
        intro x y
        obtain ⟨k, hxk, hyk⟩ := hdir (index x) (index y)
        have hx : (x : C) ∈ A k := hxk (hindex x)
        have hy : (y : C) ∈ A k := hyk (hindex y)
        rw [hvalue (x ⊔ y) k (BooleanSubalgebra.sup_mem hx hy),
          hvalue x k hx, hvalue y k hy]
        exact map_sup (q k) (⟨x, hx⟩ : A k) (⟨y, hy⟩ : A k)
      map_inf' := by
        intro x y
        obtain ⟨k, hxk, hyk⟩ := hdir (index x) (index y)
        have hx : (x : C) ∈ A k := hxk (hindex x)
        have hy : (y : C) ∈ A k := hyk (hindex y)
        rw [hvalue (x ⊓ y) k (BooleanSubalgebra.inf_mem hx hy),
          hvalue x k hx, hvalue y k hy]
        exact map_inf (q k) (⟨x, hx⟩ : A k) (⟨y, hy⟩ : A k) }
  obtain ⟨f, hf⟩ := sikorskiExtension L fL
  refine ⟨f, ?_⟩
  intro i x
  exact (hf ⟨x, ⟨i, x.property⟩⟩).trans (hvalue ⟨x, ⟨i, x.property⟩⟩ i x.property)

end Paper.BooleanAlgebra
