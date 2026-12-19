import Paper.CategoryTheory.LocalLift
import Paper.CategoryTheory.FiniteCoverTypeSheaf
import Paper.CategoryTheory.AddCommGrpSheafForget
import Paper.Topology.FiniteCoverPartition
import Paper.Topology.ClopenTestSpace
import Mathlib.CategoryTheory.Sites.Sheaf

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

/-! The finite-cover argument in Proposition 10.9, isolated so it can be reused. -/

/-- Evaluation at an extremally disconnected test space sends epimorphisms of
bounded abelian sheaves to surjections.

Source: the proof of Proposition 10.9, `literature/nonfree_tree_algebra_lecture.pdf`,
p. 69.  The local-lift lemma supplies a finite cover and local lifts.  The
finite-cover partition theorem refines it to disjoint clopen test subspaces;
the underlying sheaf's finite-cover gluing criterion then produces a global
lift.  On distinct pieces the overlap is empty, so the empty-cover sheaf
condition makes its value subsingleton.  The argument includes empty covers
and empty pieces and uses no pointwise-surjectivity assumption on the given
epimorphism. -/
theorem evaluation_surjective_of_extremallyDisconnected
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {M N : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}}
    (q : M ⟶ N) [Epi q] (X : TestSpaceCategory κ)
    [ExtremallyDisconnected X.obj] :
    Function.Surjective (q.hom.app (op X)) := by
  let hκ0 : Cardinal.aleph0 ≤ κ := hκ.1.le
  intro n
  obtain ⟨k, U, p, m, hp, hm⟩ := epi_hasFiniteCoverLifts hκ q X n
  obtain ⟨V, hVcl, hVdisj, hVun, s, hs⟩ :=
    exists_clopen_partition_of_finite_cover
      (fun j : Fin k => (U j).obj)
      (fun j : Fin k ↦ ConcreteCategory.hom (C := CompHaus) (p j).hom)
      hp
  let W : Fin k → TestSpaceCategory κ := fun j ↦
    clopenTestSpace X ⟨V j, hVcl j⟩
  let q' : ∀ j, W j ⟶ X := fun j ↦
    clopenTestSpaceι X ⟨V j, hVcl j⟩
  let r' : ∀ j, W j ⟶ U j := fun j ↦
    ObjectProperty.homMk (ConcreteCategory.ofHom (s j))
  have hq' : ∀ j, r' j ≫ p j = q' j := by
    intro j
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro z
    exact hs j z
  have hcover' : IsCoveringFamily X W q' := by
    intro x
    have hx : x ∈ ⋃ j, V j := by rw [hVun]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    exact ⟨j, ⟨x, hxj⟩, rfl⟩
  let m' : ∀ j, M.obj.obj (op (W j)) := fun j ↦
    M.obj.map (r' j).op (m j)
  have hm' : ∀ j, q.hom.app (op (W j)) (m' j) = N.obj.map (q' j).op n := by
    intro j
    have hn := q.hom.naturality (r' j).op
    have hn' := congrArg (fun f : M.obj.obj (op (U j)) ⟶
        N.obj.obj (op (W j)) ↦
      (ConcreteCategory.hom (C := AddCommGrpCat) f) (m j)) hn
    change q.hom.app (op (W j)) (m' j) =
      N.obj.map (r' j).op (q.hom.app (op (U j)) (m j)) at hn'
    rw [hn', hm j, ← ConcreteCategory.comp_apply, ← N.obj.map_comp, ← op_comp, hq' j]
  have hsub : ∀ (j l : Fin k) (hjl : j ≠ l),
      Subsingleton (M.obj.obj (op (testSpaceOverlap hκ0 (q' j) (q' l)))) := by
    intro j l hjl
    let Z := testSpaceOverlap hκ0 (q' j) (q' l)
    letI : IsEmpty Z.obj := ⟨fun z ↦ by
      have hzj : (ConcreteCategory.hom (C := CompHaus) (q' j).hom) z.1.1 ∈ V j := by
        exact z.1.1.property
      have hzl : (ConcreteCategory.hom (C := CompHaus) (q' l).hom) z.1.2 ∈ V l := by
        exact z.1.2.property
      have hz : (ConcreteCategory.hom (C := CompHaus) (q' j).hom) z.1.1 =
          (ConcreteCategory.hom (C := CompHaus) (q' l).hom) z.1.2 := z.2
      exact Set.disjoint_left.mp (hVdisj hjl) hzj (hz ▸ hzl)⟩
    have hbot : (⊥ : Sieve Z) ∈ generatedTopology κ hκ0 Z := by
      apply (coveringCoverage κ hκ0).mem_toGrothendieck_sieves_of_superset
        (R := Presieve.ofArrows (fun _ : Empty ↦ Z) (fun _ ↦ 𝟙 Z))
      · simp [Presieve.ofArrows_of_isEmpty]
      · exact ⟨Empty, inferInstance, (fun _ ↦ Z), (fun _ ↦ 𝟙 Z),
          (fun x ↦ isEmptyElim x), rfl⟩
    have hT := Sheaf.isTerminalOfBotCover M Z hbot
    exact ⟨fun a b ↦ by
      have hz : (𝟙 (M.obj.obj (op Z)) : M.obj.obj (op Z) ⟶ M.obj.obj (op Z)) = 0 :=
        hT.hom_ext _ _
      have ha := congrArg (fun f : M.obj.obj (op Z) ⟶ M.obj.obj (op Z) ↦
        (ConcreteCategory.hom (C := AddCommGrpCat) f) a) hz
      have hb := congrArg (fun f : M.obj.obj (op Z) ⟶ M.obj.obj (op Z) ↦
        (ConcreteCategory.hom (C := AddCommGrpCat) f) b) hz
      have ha' : a = 0 := by simpa using ha
      have hb' : b = 0 := by simpa using hb
      exact ha'.trans hb'.symm⟩
  have hcompat : ∀ j l,
      M.obj.map (testSpaceOverlapFst hκ0 (q' j) (q' l)).op (m' j) =
        M.obj.map (testSpaceOverlapSnd hκ0 (q' j) (q' l)).op (m' l) := by
    intro j l
    by_cases hjl : j = l
    · subst l
      have heq : testSpaceOverlapFst hκ0 (q' j) (q' j) =
          testSpaceOverlapSnd hκ0 (q' j) (q' j) := by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro z
        apply Subtype.ext
        exact z.property
      rw [heq]
    · let Z := testSpaceOverlap hκ0 (q' j) (q' l)
      letI : Subsingleton (M.obj.obj (op Z)) := hsub j l hjl
      exact Subsingleton.elim _ _
  let P := M.1 ⋙ forget AddCommGrpCat
  have hP : Presieve.IsSheaf (generatedTopology κ hκ0) P :=
    (addCommGrpSheaf_iff_forget _ _).mp M.2
  obtain ⟨a, ha, hauniq⟩ :=
    (finiteCoverTypeSheafCriterion hκ0 P).mp hP X W q' hcover' m' hcompat
  let PN := N.1 ⋙ forget AddCommGrpCat
  have hPN : Presieve.IsSheaf (generatedTopology κ hκ0) PN :=
    (addCommGrpSheaf_iff_forget _ _).mp N.2
  let n' : ∀ j, PN.obj (op (W j)) := fun j ↦ N.obj.map (q' j).op n
  have hncompat : ∀ j l,
      PN.map (testSpaceOverlapFst hκ0 (q' j) (q' l)).op (n' j) =
        PN.map (testSpaceOverlapSnd hκ0 (q' j) (q' l)).op (n' l) := by
    intro j l
    have heq : testSpaceOverlapFst hκ0 (q' j) (q' l) ≫ q' j =
        testSpaceOverlapSnd hκ0 (q' j) (q' l) ≫ q' l := by
      apply ObjectProperty.hom_ext
      exact CompHausLike.pullback.condition (q' j).hom (q' l).hom
    have heqop := congrArg (fun f => f.op) heq
    have hmap := congrArg (fun f =>
      (ConcreteCategory.hom (C := AddCommGrpCat) (N.obj.map f)) n) heqop
    change (ConcreteCategory.hom (N.obj.map (testSpaceOverlapFst hκ0
      (q' j) (q' l)).op))
        ((ConcreteCategory.hom (N.obj.map (q' j).op)) n) =
      (ConcreteCategory.hom (N.obj.map (testSpaceOverlapSnd hκ0
        (q' j) (q' l)).op))
        ((ConcreteCategory.hom (N.obj.map (q' l).op)) n)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    exact hmap
  obtain ⟨_, _, hnuniq⟩ :=
    (finiteCoverTypeSheafCriterion hκ0 PN).mp hPN X W q' hcover' n' hncompat
  refine ⟨a, ?_⟩
  have hqa := hnuniq (q.hom.app (op X) a) (by
    intro j
    have hn := q.hom.naturality (q' j).op
    have hn' := congrArg (fun f : M.obj.obj (op X) ⟶
        N.obj.obj (op (W j)) ↦
      (ConcreteCategory.hom (C := AddCommGrpCat) f) a) hn
    change q.hom.app (op (W j)) (P.map (q' j).op a) =
      N.obj.map (q' j).op (q.hom.app (op X) a) at hn'
    exact (hn'.symm).trans (by rw [ha j, hm' j]))
  have hn : n = _ := hnuniq n (by intro j; rfl)
  exact hqa.trans hn.symm

end Paper
