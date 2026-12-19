import Paper.BooleanAlgebra.TestFamily
import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.Interval
import Mathlib.Order.Hom.BoundedLattice
import Paper.Cardinal.Bounds
import Paper.Tree.Stationary
import Paper.Tree.Algebra
import Paper.Tree.Generators
import Paper.Tree.Knaster
import Paper.Tree.KnasterViaFiniteCells
import Paper.Tree.AlgebraSize
import Paper.BooleanAlgebra.KnasterOrderIso
import Paper.BooleanAlgebra.SmallModel
import Targets.ComplementaryIntervalOmission

/-!
# Test algebras omitted from complementary insertion intervals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.22 and its proof,
page 57, using Definitions 7.5 and 7.6 on page 46.

The existentially quantified `TestFamily` includes the cardinal and all its required
properties. The insertion point is an element of stage `γ`; the stage embedding carries it
to the final stage `⊤` before its Boolean complement is taken. An embedding into the
relative interval means an injective bounded lattice homomorphism, so it preserves the
relative unit as well as the Boolean operations.
-/

universe u

namespace Paper

/-- There is a test family such that, in every insertion chain with countable initial dense
subalgebra, `Eγ` does not embed into the final interval complementary to the insertion point
at stage `γ`.

Source: Proposition 7.22 and its proof, page 57 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The cardinal, its uncountability and regularity, and `λ ^ ℵ₀ = λ` are included in `F` by
Definition 7.5. Density of the initial subalgebra, completeness and ccc of the stages, the
successor insertions and the limit rule are included in `K` by Definition 7.6. Only the
countability of the initial dense subalgebra is an additional chain hypothesis here.

Proof: Choose the cardinal `λ = (2 ^ (2 ^ ℵ₀))⁺` from Lemma 4.5. Cantor's theorem makes
it uncountable; that lemma gives its regularity and `λ ^ ℵ₀ = λ`. Take the stationary-supremum
trees `Iγ` of Definition 4.10, and put `Eγ = BA(Iγ)` with the node generators of Definition
3.10. There is one such algebra for every `γ < λ`.

There are at most `λ` finite nodes: each is specified by a finite list of labels below `λ`
and finitely many constructor tags. Adjoin a padding symbol to the alphabet and encode each
finite list by a countable sequence; the enlarged alphabet still has cardinality `λ`, so
`λ ^ ℵ₀ = λ` gives the bound. Infinite nodes are countable sequences of triples of labels,
which can likewise be coded by countable sequences of labels and tags, giving the same
bound. Thus `Iγ` has at most `λ` nodes. Every element of `BA(Iγ)` is a finite Boolean term
in these generators, so the same finite-list bound gives `|Eγ| ≤ λ`. These cardinal bounds
also allow the carriers to be represented in the cardinal's universe when the ordinal-based
tree presentation initially lives in a larger universe; transporting the Boolean operations
and specified generators along these bijections changes none of the assertions.

The root is a node of every `Iγ`. Corollary 3.17 makes its generator nonzero, so each `Eγ`
is nontrivial. Lemma 6.17 makes every `Eγ` Knaster, and the presentation of Definition 3.10
says precisely that its node generators generate it. These facts give a `TestFamily`; its
factors `Gγ` are the countable coproducts of the distinct copies prescribed in Definition
7.5, with the copied generators.

Fix any insertion chain `K` for this family with countable initial dense algebra and fix
`γ < λ`. Proposition 7.21 applies to exactly this tree family and chain. It forbids an
embedding of `Eγ` into `Cλ ↾ ¬uγ`, where the old-stage element `uγ` is identified with its
image in `Cλ`. In the bundled chain this image is `K.embedding le_top
(K.successor γ).parameters.element`. Bounded lattice homomorphisms between Boolean
algebras preserve complements, so taking the complement after this transport gives the
same relative interval. Proposition 7.21 therefore says that every bounded lattice
homomorphism into this interval fails to be injective, as asserted. If the interval bound
is zero it is a singleton, so nontriviality gives the same conclusion; no positivity
condition on the insertion point or on its complement is needed. Since the chain and
index were arbitrary, the one chosen family has the property for all of them.
-/
theorem exists_testFamily_complementaryOmission :
    ∃ F : TestFamily.{u}, ∀ K : InsertionChain F,
      (K.initial.dense : Set K.initial.Carrier).Countable → ∀ γ : F.Index,
        ∀ f : BoundedLatticeHom (F.E γ)
          (BooleanInterval
            ((K.embedding (show (γ : InsertionChainIndex F) ≤ ⊤ from le_top)
              (K.successor γ).parameters.element)ᶜ)),
          ¬ Function.Injective f := by
  classical
  have hlam : Cardinal.aleph0 < Cardinals.lam.{u} :=
    (Cardinal.cantor Cardinal.aleph0).trans
      ((Cardinal.cantor Cardinals.c.{u}).trans (Order.lt_succ Cardinals.theta.{u}))
  let κ : Cardinal.{u + 1} := Cardinal.lift.{u + 1, u} Cardinals.lam.{u}
  have hκ : Cardinal.aleph0 ≤ κ := by
    simpa only [κ, Cardinal.lift_aleph0] using
      Cardinal.lift_le.{u + 1, u}.mpr hlam.le
  have hpow : κ ^ Cardinal.aleph0 = κ := by
    have h : Cardinals.lam.{u} ^ Cardinal.aleph0 = Cardinals.lam.{u} :=
      cardinal_bounds.{u}.2.2.2.2
    simpa only [κ, Cardinal.lift_power, Cardinal.lift_aleph0] using
      congrArg Cardinal.lift.{u + 1, u} h
  have hmodels : ∀ γ : (Cardinals.lam.{u}).ord.ToType,
      ∃ (C : Type u) (_ : BooleanAlgebra C),
        ∃ _e : (stationaryTree γ).Algebra ≃o C,
          Cardinal.mk C ≤ Cardinals.lam.{u} := by
    intro γ
    apply exists_small_booleanAlgebra_orderIso
    have hlabels : Cardinal.mk (Set.Iio (Cardinals.lam.{u}).ord) ≤ κ := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    rw [Cardinal.lift_id'.{u, u + 1}]
    exact (stationaryTree γ).cardinal_algebra_le
        (Cardinal.ord_pos.mpr (Cardinal.succ_pos _)) κ hlabels hκ hpow
  choose E inst e hsize using hmodels
  let : ∀ γ, BooleanAlgebra (E γ) := inst
  let F : TestFamily.{u} :=
    { lam := Cardinals.lam.{u}
      uncountable := hlam
      regular := cardinal_bounds.{u}.1
      power_aleph0 := cardinal_bounds.{u}.2.2.2.2
      E := E
      nontrivial := fun γ ↦ by
        refine ⟨⟨e γ ((stationaryTree γ).generator (stationaryTree γ).root), ⊥, ?_⟩⟩
        intro h
        apply ((stationaryTree γ).generator_nonzero_and_injective).1
          (stationaryTree γ).root
        exact (e γ).injective (h.trans (map_bot (e γ)).symm)
      knaster := fun γ ↦ IsKnaster.of_orderIso.{u, u + 1}
        (stationaryTree γ).isKnasterViaFiniteCells (e γ)
      size_le := hsize
      generators := fun γ ↦ e γ '' Set.range (stationaryTree γ).generator
      generates := by
        intro γ U hU hbot hcompl hinf hsup b
        have hb := (stationaryTree γ).presentation.generates ((e γ) ⁻¹' U)
          (fun v ↦ hU ⟨e γ ((stationaryTree γ).generator v),
            ⟨(stationaryTree γ).generator v, ⟨v, rfl⟩, rfl⟩⟩)
          (by simpa only [Set.mem_preimage, map_bot] using hbot)
          (fun ha ↦ by simpa only [Set.mem_preimage, map_compl'] using hcompl ha)
          (fun ha hb ↦ by simpa only [Set.mem_preimage, map_inf] using hinf ha hb)
          (fun ha hb ↦ by simpa only [Set.mem_preimage, map_sup] using hsup ha hb)
          ((e γ).symm b)
        simpa only [Set.mem_preimage, OrderIso.apply_symm_apply] using hb }
  refine ⟨F, ?_⟩
  intro K hK γ f hf
  have hTree : ∀ δ : F.Index,
      ∃ e' : (stationaryTree δ).Algebra ≃o F.E δ,
        F.generators δ = e' '' Set.range (stationaryTree δ).generator :=
    fun δ ↦ ⟨e δ, rfl⟩
  apply treeAlgebra_not_embeddable_complementary_interval rfl hTree K hK γ
  let g : BoundedLatticeHom (stationaryTree γ).Algebra (F.E γ) :=
    { toFun := e γ
      map_sup' := (e γ).map_sup
      map_inf' := (e γ).map_inf
      map_top' := (e γ).map_top
      map_bot' := (e γ).map_bot }
  exact ⟨f.comp g, hf.comp (e γ).injective⟩

end Paper
