import Paper.BooleanAlgebra.DirectedBooleanLimit
import Paper.BooleanAlgebra.ContinuousRegularDiagram
import Paper.BooleanAlgebra.RegularDiagramCompletion
import Paper.BooleanAlgebra.DirectedDiagramQuotient
import Paper.BooleanAlgebra.DenseEmbeddingCCC
import Paper.BooleanAlgebra.DenseCompletionSize
import Paper.BooleanAlgebra.DenseRegularRestriction
import Paper.BooleanAlgebra.InsertionChain

/-!
# A complete limit stage with compatible quotient maps

Source: the construction after Lemma 7.10, p. 49, Lemma 8.6, p. 60, and the limit
paragraph of Theorem 8.2, p. 62 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- A continuous regular diagram of dense complete ccc stages has a new complete ccc
stage carrying the dense union, compatible complete embeddings and a compatible quotient,
with the same cardinal bound.

Source: the construction after Lemma 7.10, p. 49, the size count in Lemma 8.6, p. 60,
and the limit paragraph of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Form the algebraic direct limit of the designated dense algebras. Its canonical
maps are injective, compatible, covering and regular. Their ranges form a continuous
well-ordered union of ccc algebras, so the direct limit is ccc. Its disjoint-union
cardinal bound is at most `κ * κ = κ`. Complete this regular cone, using each old stage
as the completion of its designated dense algebra. Uniqueness of complete extensions
gives all equations with old transition maps. Designate the range of the direct-limit
completion embedding as the new dense algebra. Density transfers ccc, and the
countable-dense-join cardinal bound gives size at most `κ ^ aleph0 = κ`. Every member
of this designated dense algebra comes from an old dense stage, by coverage of the
algebraic limit. Restrict the complete cone maps to the dense subalgebras: they are
regular by the dense restriction theorem for complete embeddings. Finally extend all
old quotients along the compatible injective complete
cone by the directed-diagram quotient theorem. The target may have any universe;
neither size nor ccc of the target is used. A singleton or a last stage is allowed. -/
theorem exists_quotientLimitStage {I : Type u}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {Q : Type v} [CompleteBooleanAlgebra Q]
    (S : I → InsertionStage.{u})
    (hSdense : ∀ i, IsOrderDense ((S i).dense : Set (S i).Carrier))
    (hSccc : ∀ i, BooleanAlgebra.IsCCC (S i).Carrier)
    (e : ∀ i k, i ≤ k → BoundedLatticeHom (S i).Carrier (S k).Carrier)
    (he : ∀ i k h, BooleanAlgebra.IsJoinPreservingEmbedding (e i k h))
    (d : ∀ i k, i ≤ k → BoundedLatticeHom (S i).dense (S k).dense)
    (hd : ∀ i k h, (S k).dense.subtype.comp (d i k h) =
      (e i k h).comp (S i).dense.subtype)
    (hdregular : ∀ i k h, BooleanAlgebra.IsRegularEmbedding (d i k h))
    (hdid : ∀ i, d i i le_rfl = BoundedLatticeHom.id (S i).dense)
    (hdcomp : ∀ i k l (hik : i ≤ k) (hkl : k ≤ l),
      (d k l hkl).comp (d i k hik) = d i l (hik.trans hkl))
    (hcontinuous : ∀ i, Order.IsSuccLimit i →
      ∀ a : (S i).dense, ∃ k, ∃ h : k < i, ∃ b, d k i h.le b = a)
    (q : ∀ i, BoundedLatticeHom (S i).Carrier Q)
    (hq : ∀ i k h, (q k).comp (e i k h) = q i)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hpow : κ ^ Cardinal.aleph0 = κ) (hI : Cardinal.mk I ≤ κ)
    (hsize : ∀ i, Cardinal.mk (S i).dense ≤ κ) :
    ∃ (T : InsertionStage.{u})
      (E : ∀ i, BoundedLatticeHom (S i).Carrier T.Carrier)
      (r : BoundedLatticeHom T.Carrier Q),
      BooleanAlgebra.IsCCC T.Carrier ∧ IsOrderDense (T.dense : Set T.Carrier) ∧
      Cardinal.mk T.Carrier ≤ κ ∧
      (∀ i, BooleanAlgebra.IsJoinPreservingEmbedding (E i)) ∧
      (∀ i k h, (E k).comp (e i k h) = E i) ∧
      (∀ i, r.comp (E i) = q i) ∧
      ∃ J : ∀ i, BoundedLatticeHom (S i).dense T.dense,
        (∀ i, T.dense.subtype.comp (J i) = (E i).comp (S i).dense.subtype) ∧
        (∀ i, BooleanAlgebra.IsRegularEmbedding (J i)) ∧
        (∀ i k h, (J k).comp (d i k h) = J i) ∧
        ∀ a : T.dense, ∃ i b, J i b = a := by
  classical
  let A (i : I) : Type u := (S i).dense
  obtain ⟨B, hB, j, hjinj, hjcomp, hjcover, hBsize⟩ :=
    BooleanAlgebra.exists_directedBooleanLimit A d hdid hdcomp
      (fun i k h ↦ (hdregular i k h).1)
  let : BooleanAlgebra B := hB
  have hAccc (i : I) : BooleanAlgebra.IsCCC (A i) :=
    BooleanAlgebra.isCCC_of_injective_inf_bot (S i).dense.subtype
      (S i).dense.subtype_injective (map_bot _) (map_inf _) (hSccc i)
  have hBccc : BooleanAlgebra.IsCCC B :=
    BooleanAlgebra.isCCC_of_continuous_regular_diagram A d hdregular j hjinj hjcomp
      hAccc hcontinuous hjcover
  have hjregular (i : I) : BooleanAlgebra.IsRegularEmbedding (j i) :=
    BooleanAlgebra.regularEmbedding_of_directed_cone A d hdregular j hjinj hjcomp
      hjcover i
  have hBκ : Cardinal.mk B ≤ κ := by
    calc
      Cardinal.mk B ≤ Cardinal.sum (fun i ↦ Cardinal.mk (A i)) := hBsize
      _ ≤ Cardinal.mk I * ⨆ i, Cardinal.mk (A i) := Cardinal.sum_le_mk_mul_iSup _
      _ ≤ κ := Cardinal.mul_le_of_le hκ hI (ciSup_le' hsize)
  let CA (i : I) : BooleanCompletionData (A i) :=
    { Carrier := (S i).Carrier
      embedding := (S i).dense.subtype
      embedding_injective := (S i).dense.subtype_injective
      orderDense := by
        change IsOrderDense (Set.range ((↑) : (S i).dense → (S i).Carrier))
        rw [Subtype.range_coe]
        exact hSdense i }
  have hext (i k : I) (h : i ≤ k) :
      BooleanAlgebra.IsCompletionExtension (d i k h) (CA i) (CA k) (e i k h) := by
    refine ⟨he i k h, ?_⟩
    intro a
    exact (DFunLike.congr_fun (hd i k h) a).symm
  obtain ⟨CB, E, hE, hEcomp⟩ :=
    BooleanAlgebra.exists_completion_of_regular_cone A d j hjcomp hjregular CA e hext
  let D : BooleanSubalgebra CB.Carrier := BooleanSubalgebra.map CB.embedding ⊤
  have hDrange : (D : Set CB.Carrier) = Set.range CB.embedding := by
    ext x
    simp only [D, BooleanSubalgebra.coe_map, BooleanSubalgebra.coe_top, Set.image_univ]
  have hDdense : IsOrderDense (D : Set CB.Carrier) := by
    rw [hDrange]
    exact CB.orderDense
  have hCBccc : BooleanAlgebra.IsCCC CB.Carrier :=
    BooleanAlgebra.isCCC_of_dense_embedding CB.embedding CB.embedding_injective
      CB.orderDense hBccc
  have hDκ : Cardinal.mk D ≤ κ := by
    change Cardinal.mk ↥(D : Set CB.Carrier) ≤ κ
    rw [hDrange]
    exact Cardinal.mk_range_le.trans hBκ
  have hCBκ : Cardinal.mk CB.Carrier ≤ κ :=
    BooleanAlgebra.cardinal_mk_le_of_dense hCBccc D hDdense hpow hDκ
  let T : InsertionStage.{u} := { Carrier := CB.Carrier, dense := D }
  let J (i : I) : BoundedLatticeHom (S i).dense D :=
    { toFun := fun a ↦ ⟨CB.embedding (j i a), by
        change CB.embedding (j i a) ∈ (D : Set CB.Carrier)
        rw [hDrange]
        exact ⟨j i a, rfl⟩⟩
      map_bot' := by apply Subtype.ext; exact (map_bot (j i) ▸ map_bot CB.embedding)
      map_top' := by apply Subtype.ext; exact (map_top (j i) ▸ map_top CB.embedding)
      map_sup' := fun a b ↦ Subtype.ext (by
        change CB.embedding (j i (a ⊔ b)) = CB.embedding (j i a) ⊔ CB.embedding (j i b)
        rw [map_sup, map_sup])
      map_inf' := fun a b ↦ Subtype.ext (by
        change CB.embedding (j i (a ⊓ b)) = CB.embedding (j i a) ⊓ CB.embedding (j i b)
        rw [map_inf, map_inf]) }
  have hJ (i : I) : D.subtype.comp (J i) = (E i).comp (S i).dense.subtype := by
    ext a
    exact ((hE i).2 a).symm
  have hJcover : ∀ a : D, ∃ i b, J i b = a := by
    intro a
    have ha : a.val ∈ Set.range CB.embedding := hDrange ▸ a.property
    obtain ⟨b, hb⟩ := ha
    obtain ⟨i, c, rfl⟩ := hjcover b
    exact ⟨i, c, Subtype.ext hb⟩
  have hJcomp (i k : I) (h : i ≤ k) : (J k).comp (d i k h) = J i := by
    ext a
    exact congrArg CB.embedding (DFunLike.congr_fun (hjcomp i k h) a)
  have hJregular (i : I) : BooleanAlgebra.IsRegularEmbedding (J i) := by
    obtain ⟨J', hJ', hreg⟩ := BooleanAlgebra.regularEmbedding_dense_restriction
      (S i).dense (hSdense i) D (E i) (hE i).1 (by
        intro a ha
        exact ((hE i).2 ⟨a, ha⟩).symm ▸ (J i ⟨a, ha⟩).property)
    have heq : J' = J i := by
      ext a
      exact DFunLike.congr_fun (hJ'.trans (hJ i).symm) a
    exact heq ▸ hreg
  obtain ⟨r, hr⟩ := BooleanAlgebra.exists_extension_of_directed_diagram
    (fun i ↦ (S i).Carrier) e E (fun i ↦ (hE i).1.1) hEcomp q hq
  exact ⟨T, E, r, hCBccc, hDdense, hCBκ, fun i ↦ (hE i).1,
    hEcomp, hr, J, hJ, hJregular, hJcomp, hJcover⟩

end Paper
