import Paper.CategoryTheory.FreeCondensed
import Paper.CategoryTheory.FiniteBranch
import Paper.Topology.ExtremallyDisconnected
import Paper.CategoryTheory.FreeCondensedPoint
import Paper.CategoryTheory.FreeMapSection
import Paper.CategoryTheory.FreeEvaluation
import Paper.CategoryTheory.LocalSheafification
import Paper.CategoryTheory.GeneratorRestriction
import Paper.Topology.FiniteCoverBasis
import Paper.Topology.FiniteCoverPartition

/-!
# Existence and pointwise values of finite branch representations

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11(ii), p. 69,
with proof on p. 70.

For an extremally disconnected test space `X`, every morphism `Z[X] ⟶ Z[Y]`
has a finite branch representation in the sense of Definition 10.10. Each
representation satisfies the paper's pointwise formula. We express that formula
in the ordinary free abelian group on `Y`, using the inverse of the canonical
additive equivalence from Lemma 10.11(i).
-/

universe u

open CategoryTheory Opposite
open scoped BigOperators

namespace Paper

/-- Lemma 10.11(ii): finite branch representations exist for extremally
disconnected sources, and every such representation gives the stated pointwise
formula in the ordinary free abelian group on `Y`.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11(ii), p. 69,
and its proof on p. 70. The representation data is Definition 10.10, p. 69.

Proof: Let `s = φ_X([id_X])` be the section corresponding to `φ`. By local
existence for sheafification, a finite jointly surjective family `q_j : U_j → X`
covers `X` and on each member `s` is represented by an element of the raw free
abelian presheaf. Each representative is a finite integral combination of
continuous maps `U_j → Y`; the canonical universe lift of the raw generators
does not change this description. Apply the finite-cover partition theorem to
this family, using compact Hausdorffness and extremal disconnectedness of `X`.
It gives a finite clopen partition `V_j` and continuous maps `t_j : V_j → U_j`
with `q_j ∘ t_j` equal to the inclusion of `V_j`. Pull the representative on
`U_j` back along `t_j`. Naturality of the sheafification unit sends each branch
generator `[f]` to `[f ∘ t_j]`, and restrictions preserve sums and integer
multiples. Thus these restricted sums equal the restrictions of `s` on the
whole pieces. Each clopen subtype is a test space at the same bound `κ`.
Reindex the finite partition and each finite branch list by a `Fin` type to
obtain all fields of `FiniteBranchRepresentation hκ φ`, proving existence.

For the formula, take any representation `R`, any piece `i`, and a point `x`
of that piece. Restrict the equality `R.represents i` along the point map
`∗ → V_i` with value `x`. On the left, functoriality identifies this restriction
with restriction of `s` along the point `x.val : ∗ → X`. Naturality of `φ` and
the generator-restriction formula identify that value with `φ_∗([x.val])`.
On the right, restrictions preserve the finite sum and integer coefficients,
and restricting each generator `[R.branch i a]` gives the generator of its
value `(R.branch i a)(x)`. Apply the inverse additive equivalence of part (i).
It sends each point bracket `[y]` to `FreeAbelianGroup.of y` and preserves the
sum and integer multiples. This is the displayed equality.

No nonemptiness of either space or of any piece is needed. Empty source spaces
admit the empty partition; formulas on empty pieces are vacuous. Empty branch
lists give the zero sum, and repeated branches, zero coefficients, and negative
coefficients are all retained.
-/
theorem finiteBranchRepresentation_exists_and_pointwise {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X Y : TestSpaceCategory κ)
    [ExtremallyDisconnected X.obj]
    (φ : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y) :
    Nonempty (FiniteBranchRepresentation hκ φ) ∧
      ∀ (R : FiniteBranchRepresentation hκ φ) (i : Fin R.pieceCount)
        (x : (clopenTestSpace X (R.piece i)).obj),
        (freeCondensedPointEquiv hκ Y).symm
            (φ.hom.app (op (pointTestSpace hκ))
              (freeCondensedBracket hκ X (pointTestSpace hκ)
                (testSpacePointMap hκ X x.val))) =
          ∑ a, R.coeff i a • FreeAbelianGroup.of ((R.branch i a).hom x) := by
  have finite_sum_decomp : ∀ {α : Type (u+1)} (a : FreeAbelianGroup α),
      ∃ n : ℕ, ∃ c : Fin n → ℤ, ∃ g : Fin n → α,
        a = ∑ i, c i • FreeAbelianGroup.of (g i) := by
    intro α a
    induction a using FreeAbelianGroup.induction_on with
    | zero =>
        refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
        simp
    | of x =>
        refine ⟨1, fun _ => 1, fun _ => x, ?_⟩
        simp
    | neg x ih =>
        rcases ih with ⟨n, c, g, hg⟩
        refine ⟨n, fun i => - c i, g, ?_⟩
        rw [hg]
        simp only [neg_smul]
        rw [← Finset.sum_neg_distrib]
    | add x y ihx ihy =>
        rcases ihx with ⟨n, c, g, hg⟩
        rcases ihy with ⟨m, d, h, hh⟩
        refine ⟨n + m,
          Fin.addCases (motive := fun _ => ℤ) c d,
          Fin.addCases (motive := fun _ => α) g h, ?_⟩
        rw [hg, hh]
        let f : Fin (n+m) → FreeAbelianGroup α := fun i =>
          (Fin.addCases (motive := fun _ => ℤ) c d i) •
            FreeAbelianGroup.of ((Fin.addCases (motive := fun _ => α) g h) i)
        calc
          (∑ i, c i • FreeAbelianGroup.of (g i)) +
              ∑ i, d i • FreeAbelianGroup.of (h i) =
            ∑ z : Fin n ⊕ Fin m, f (finSumFinEquiv z) := by
                  rw [Fintype.sum_sum_type]
                  simp [f, Fin.addCases, finSumFinEquiv]
          _ = ∑ i : Fin (n+m), f i := Equiv.sum_comp finSumFinEquiv f
  letI : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  let s := freeCondensedMapSection hκ X Y φ
  have hs := (CategoryTheory.localSheafification
    (generatedTopology κ hκ.1.le) (freePresheaf (κ := κ) Y)).1 X s
  obtain ⟨k, U, p, hp, hmem⟩ :=
    exists_finiteCover_of_mem_generatedTopology hκ.1.le
      (Presheaf.imageSieve (toSheafify (generatedTopology κ hκ.1.le)
        (freePresheaf (κ := κ) Y)) s) hs
  choose m hm using hmem
  choose n c g hg using fun j => finite_sum_decomp (m j)
  obtain ⟨V, hVcl, hVdis, hVcover, t, ht⟩ :=
    exists_clopen_partition_of_finite_cover
      (fun j : Fin k => (U j).obj)
      (fun j : Fin k => ConcreteCategory.hom (p j).hom)
      (by simpa [IsCoveringFamily] using hp)
  let C : Fin k → TopologicalSpace.Clopens X.obj := fun j => ⟨V j, hVcl j⟩
  let lift : (j : Fin k) → (clopenTestSpace X (C j) ⟶ U j) :=
    fun j => ObjectProperty.homMk (ConcreteCategory.ofHom (t j))
  let branch : (j : Fin k) → Fin (n j) → (clopenTestSpace X (C j) ⟶ Y) :=
    fun j a => lift j ≫ (g j a).down
  refine ⟨⟨{
    pieceCount := k
    piece := C
    disjoint := ?_
    covers := ?_
    branchCount := n
    coeff := c
    branch := branch
    represents := by
      intro j
      have hcomp : lift j ≫ p j = clopenTestSpaceι X (C j) := by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        exact ht j x
      let η : freePresheaf (κ := κ) Y ⟶
          sheafify (generatedTopology κ hκ.1.le) (freePresheaf (κ := κ) Y) :=
        toSheafify (generatedTopology κ hκ.1.le) (freePresheaf (κ := κ) Y)
      have hmap :
          (freeCondensedAbelian hκ Y).obj.map (clopenTestSpaceι X (C j)).op s =
            (freeCondensedAbelian hκ Y).obj.map (lift j).op
              ((freeCondensedAbelian hκ Y).obj.map (p j).op s) := by
        rw [← hcomp]
        simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      have hm' : η.app (op (U j)) (m j) =
          (freeCondensedAbelian hκ Y).obj.map (p j).op s := hm j
      have hnat :
          (freeCondensedAbelian hκ Y).obj.map (lift j).op
              (η.app (op (U j)) (m j)) =
            η.app (op (clopenTestSpace X (C j)))
              ((freePresheaf Y).map (lift j).op (m j)) := by
        exact (η.naturality_apply (lift j).op (m j)).symm
      rw [hmap, ← hm', hnat]
      let L : (freePresheaf Y).obj (op (U j)) →+
          (freeCondensedAbelian hκ Y).obj.obj (op (clopenTestSpace X (C j))) :=
        (ConcreteCategory.hom (η.app (op (clopenTestSpace X (C j))))).comp
          (ConcreteCategory.hom ((freePresheaf Y).map (lift j).op))
      change L (m j) = _
      rw [hg j]
      have hsum := map_sum L
        (fun i : Fin (n j) => c j i • FreeAbelianGroup.of (g j i)) Finset.univ
      calc
        L (∑ i, c j i • FreeAbelianGroup.of (g j i)) =
            ∑ i, L (c j i • FreeAbelianGroup.of (g j i)) := by
              exact hsum
        _ = ∑ a, c j a • freeCondensedBracket hκ Y (clopenTestSpace X (C j))
            (branch j a) := by
              apply Finset.sum_congr rfl
              intro a ha
              have hz := L.map_zsmul (c j a)
                (FreeAbelianGroup.of (g j a) : (freePresheaf Y).obj (op (U j)))
              calc
                L (c j a • FreeAbelianGroup.of (g j a)) =
                    c j a • L (FreeAbelianGroup.of (g j a)) := hz
                _ = c j a • freeCondensedBracket hκ Y (clopenTestSpace X (C j))
                    (branch j a) := by
                      congr 1
  }⟩, ?_⟩
  · intro i j hij
    exact hVdis hij
  · exact hVcover
  intro R i x
  let ι := clopenTestSpaceι X (R.piece i)
  let xp := testSpacePointMap hκ (clopenTestSpace X (R.piece i)) x
  have hrep := R.represents i
  have hrest := congrArg ((freeCondensedAbelian hκ Y).obj.map xp.op) hrep
  have hxp : xp ≫ ι = testSpacePointMap hκ X x.val := by
    apply (pointMap_bijective hκ X).1
    rfl
  have heval := freeCondensedEvaluation_app hκ X
    (freeCondensedAbelian hκ Y) φ (pointTestSpace hκ)
    (xp ≫ ι)
  have heval' :
      (freeCondensedAbelian hκ Y).obj.map (xp ≫ ι).op
          (freeCondensedMapSection hκ X Y φ) =
        φ.hom.app (op (pointTestSpace hκ))
          (freeCondensedBracket hκ X (pointTestSpace hκ) (xp ≫ ι)) := by
    simpa [freeCondensedMapSection, freeCondensedEvaluation] using heval.symm
  have hleft :
      (freeCondensedAbelian hκ Y).obj.map xp.op
          ((freeCondensedAbelian hκ Y).obj.map ι.op
            (freeCondensedMapSection hκ X Y φ)) =
        φ.hom.app (op (pointTestSpace hκ))
          (freeCondensedBracket hκ X (pointTestSpace hκ)
            (testSpacePointMap hκ X x.val)) := by
    have hfun := congrArg (fun q =>
        (ConcreteCategory.hom q) (freeCondensedMapSection hκ X Y φ))
      ((freeCondensedAbelian hκ Y).obj.map_comp ι.op xp.op)
    calc
      _ = (freeCondensedAbelian hκ Y).obj.map (xp ≫ ι).op
          (freeCondensedMapSection hκ X Y φ) := by
            simpa only [op_comp, ConcreteCategory.comp_apply] using hfun.symm
      _ = φ.hom.app (op (pointTestSpace hκ))
          (freeCondensedBracket hκ X (pointTestSpace hκ)
            (testSpacePointMap hκ X x.val)) := by
              rw [heval', hxp]
  rw [← hleft]
  rw [hrest]
  let E := freeCondensedPointEquiv hκ Y
  have hgen (y : Y.obj) : E.symm
      (freeCondensedBracket hκ Y (pointTestSpace hκ)
        (testSpacePointMap hκ Y y)) = FreeAbelianGroup.of y := by
    apply E.injective
    simp [E, freeCondensedPointEquiv, freeCondensedPointLift]
  let L : (freeCondensedAbelian hκ Y).obj.obj (op (clopenTestSpace X (R.piece i))) →+
      FreeAbelianGroup Y.obj :=
    E.symm.toAddMonoidHom.comp
      (ConcreteCategory.hom ((freeCondensedAbelian hκ Y).obj.map xp.op))
  change L (∑ a, R.coeff i a •
      freeCondensedBracket hκ Y (clopenTestSpace X (R.piece i)) (R.branch i a)) = _
  have hsum := map_sum L
    (fun a : Fin (R.branchCount i) => R.coeff i a •
      freeCondensedBracket hκ Y (clopenTestSpace X (R.piece i)) (R.branch i a)) Finset.univ
  calc
    L (∑ a, R.coeff i a •
        freeCondensedBracket hκ Y (clopenTestSpace X (R.piece i)) (R.branch i a)) =
      ∑ a, L (R.coeff i a •
        freeCondensedBracket hκ Y (clopenTestSpace X (R.piece i)) (R.branch i a)) := by
          exact hsum
    _ = ∑ a, R.coeff i a • FreeAbelianGroup.of ((R.branch i a).hom x) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hz := L.map_zsmul (R.coeff i a)
        (freeCondensedBracket hκ Y (clopenTestSpace X (R.piece i)) (R.branch i a))
      rw [hz]
      change R.coeff i a • E.symm
          ((freeCondensedAbelian hκ Y).obj.map xp.op
            (freeCondensedBracket hκ Y (clopenTestSpace X (R.piece i))
              (R.branch i a))) = _
      have hr := freeCondensedBracket_restrict_point hκ Y
        (clopenTestSpace X (R.piece i)) (R.branch i a) xp
      rw [hr.1, hr.2]
      rw [hgen]
      rfl


end Paper
