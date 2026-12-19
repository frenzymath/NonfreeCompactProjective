import Paper.BooleanAlgebra.CompletionSection
import Paper.BooleanAlgebra.SplitQuotientRetraction
import Paper.BooleanAlgebra.KernelJoinDensity
import Paper.BooleanAlgebra.ScheduledInsertionQuotient
import Paper.BooleanAlgebra.ComplementaryOmission
import Paper.BooleanAlgebra.TargetIntervals
import Mathlib.Order.Hom.Set

/-!
# A Boolean retraction with an interval obstruction

Source: Theorem 8.2 and its proof, pp. 58 and 61–62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Completeness of the Boolean subalgebra means existence of least upper bounds in its inherited
order. All interval homomorphisms preserve their relative units.
-/

namespace Paper

universe u

/-- There are nontrivial complete ccc Boolean algebras `D ⊆ B` and a Boolean retraction
`p : B → D` whose kernel is order dense, such that `D ↾ d` does not embed into `B ↾ b`
for every positive `d : D` and every positive `b` in the kernel.

Source: Theorem 8.2, p. 58, and its proof, pp. 61–62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Here `∀ S : Set D, ∃ d : D, IsLUB S d` is precisely completeness in the inherited order of
`D`, retaining its existing Boolean operations. No preservation of arbitrary joins by `p`
or the inclusion of `D` is required. The interval obstruction quantifies over injective
bounded lattice homomorphisms `D ↾ d → B ↾ b`, preserving complement and relative units.

Proof:

1. Choose lambda and the test family (E_gamma,G_gamma) supplied by Proposition 7.22. Form the
coproduct H of the G_gamma and a completion Q of H as in Definition 8.3. Lambda is nonempty, each
E_gamma is nontrivial, and the rectangle test embeds each E_gamma into G_gamma and each G_gamma
into H. Thus H is nontrivial. Its completion embedding is injective, so Q is nontrivial and
complete. Do not assume ccc for Q at this point.

2. Fix the injective schedule tau of Definition 8.7. At each constructed stage beta enumerate
precisely the elements first appearing in C_beta by distinct indices xi < lambda and assign their
turns tau(beta,xi). Lemma 8.6 applies to each insertion chain with the chosen test family: each
stage has at most lambda elements and every final element appears before lambda. Thus these lists
can be chosen as stages are constructed, there is at most one element per turn, assigned elements
exist when tested, and every element of C_lambda has a turn. The schedule is fixed before the
recursion; the lists are chosen during it.

3. Start with C_0 = P(omega) and the subalgebra A_0 of finite and cofinite subsets. It is a
Boolean subalgebra because complement interchanges the two forms and finite unions and
intersections preserve them. Finite subsets are countable (encode each by a finite increasing list
of naturals), so A_0 is countable. It is order dense because each nonempty subset contains a
singleton. C_0 is complete, with joins unions, and ccc: assigning to each nonempty member of a
disjoint family its least natural number is injective. By Example 2.14 take chi : C_0 -> 2 killing
every singleton and compose it with the canonical homomorphism 2 -> Q to obtain q_0. The
singletons join to 1 in C_0 and every one has q_0-image 0.

4. At stage alpha, if its assigned element exists, is positive, and has q_alpha-image 0, let
b_alpha be that element; otherwise put b_alpha = 0. Set u_alpha = complement(b_alpha) and insert
G_alpha there. Since q_alpha(b_alpha) = 0 and Q is nontrivial, q_alpha(u_alpha) = 1 and u_alpha >
0. Apply Lemma 8.8 with the canonical inclusion iota_alpha : G_alpha -> Q. Obtain q_(alpha+1)
extending q_alpha and a unital lift g_alpha : G_alpha -> C_(alpha+1) with q_(alpha+1) g_alpha =
iota_alpha. The insertion theorem supplies the complete stage embedding and keeps the dense and
ccc invariants. A turn without a positive kernel element uses u_alpha = 1, which is an allowed
insertion.

5. At a nonzero limit delta <= lambda, take the insertion-chain limit C_delta and its compatible
embeddings of all earlier C_alpha. Their union is a Boolean subalgebra of C_delta: any finite
collection of elements lies in a common earlier stage, where its Boolean operations are computed.
Compatibility of the earlier q_alpha makes their union a well-defined Boolean homomorphism to Q.
Since Q is complete, Theorem 6.11 extends this homomorphism from that subalgebra to q_delta :
C_delta -> Q. It still agrees with every earlier q_alpha. This maintains the required
compatibility at every stage, including delta = lambda.

6. Carry out these choices by transfinite recursion through lambda and put B = C_lambda and q =
q_lambda. The insertion-chain theorem gives complete ccc B and compatible stage embeddings
preserving arbitrary joins. The embedded C_0 is nontrivial, so B is nontrivial. Transport each
g_alpha into B. Compatibility of q with the stage maps gives q g_alpha = iota_alpha for every
alpha < lambda.

7. The free-product universal property assembles the transported g_alpha into a Boolean
homomorphism j : H -> B. The two maps qj and the completion inclusion H -> Q agree on every factor
G_alpha, hence are equal by uniqueness in the coproduct universal property.

8. Apply Theorem 6.11 to the dense subalgebra H of Q and j : H -> B, using completeness of B, to
obtain s : Q -> B extending j. Then qs : Q -> Q fixes H pointwise, because qj is its inclusion
into Q. Lemma 6.13 gives qs = id_Q. In particular s is injective: if s(x) = s(y), apply q to get x
= y.

9. Let D be the image Boolean subalgebra s(Q) in B and define p : B -> D by p(b) = s(q(b)), with
codomain restricted to D. The map s : Q -> D is a Boolean isomorphism, its inverse is q restricted
to D, and p(s(x)) = s(q(s(x))) = s(x); thus p is a retraction. Transfer completeness internally
from Q to D: for X contained in D, s(join_Q {q(d) | d in X}) is its least upper bound in D, since
the order isomorphism preserves and reflects bounds. D is nontrivial by injectivity of s, and ccc
because the inclusion D -> B takes any antichain injectively to an antichain in B. Finally p(b) =
0 iff s(q(b)) = s(0), iff q(b) = 0, so ker p = ker q.

10. Write a_n for the image in B of the singleton {n} from C_0. Its arbitrary join is 1 in B
because the stage embedding C_0 -> B preserves joins. For any positive x in B, Lemma 6.2 gives x =
x meet join_n a_n = join_n (x meet a_n). If every meet were 0, this join would be 0, so choose n
with 0 < x meet a_n. Compatibility with q_0 gives q(x meet a_n) = q(x) meet q_0({n}) = 0. Thus x
meet a_n is a positive element of ker q = ker p below x. This proves order density.

11. Fix positive b in ker p and positive d in D. Let gamma < lambda be the turn assigned to b. By
Lemma 8.6 and the scheduling lemma, b is already in C_gamma. Its stage image satisfies q_gamma(b)
= q(b) = 0 by compatibility. Thus the successor rule takes b_gamma = b and u_gamma =
complement(b). Transporting to B preserves complement, so complement(u_gamma) = b there.
Proposition 7.22 therefore forbids any Boolean embedding E_gamma -> B restricted to b.

12. Let x in Q be the unique preimage s^(-1)(d), equivalently q(d). It is positive because d is
positive and s is an order isomorphism onto D. Lemma 8.4 gives an embedding E_gamma -> Q
restricted to x. Restrict the isomorphism s : Q -> D to obtain an isomorphism Q restricted to x ->
D restricted to d: it preserves and reflects the bound, and its relative complement identity is
s(x meet complement(y)) = d meet complement(s(y)). If D restricted to d embedded into B restricted
to b, compose these three unital interval maps. The composite is an embedding E_gamma -> B
restricted to b, contradicting Step 11. This proves the required obstruction for every positive b
in the kernel and every positive d in D.
-/
theorem exists_booleanRetractionObstruction :
    ∃ (B : Type u) (_ : CompleteBooleanAlgebra B),
      Nontrivial B ∧ BooleanAlgebra.IsCCC B ∧
        ∃ D : BooleanSubalgebra B,
          Nontrivial D ∧ (∀ S : Set D, ∃ d : D, IsLUB S d) ∧ BooleanAlgebra.IsCCC D ∧
            ∃ p : BoundedLatticeHom B D,
              IsBooleanRetraction D p ∧ IsOrderDense (booleanKernel p) ∧
                ∀ b : B, ⊥ < b → b ∈ booleanKernel p → ∀ d : D, ⊥ < d →
                  ∀ f : BoundedLatticeHom (BooleanInterval d) (BooleanInterval b),
                    ¬ Function.Injective f := by
  classical
  obtain ⟨F, hF⟩ := exists_testFamily_complementaryOmission.{u}
  let T := F.target
  let _ : ∀ γ, Nontrivial (F.G γ) := fun γ ↦
    Function.Injective.nontrivial
      ((rectangleTest (F.factor γ).inclusion (F.factor γ).isCoproduct).2.1 0)
  have : Nontrivial T.H := Function.Injective.nontrivial
    ((rectangleTest T.coproduct.inclusion T.coproduct.isCoproduct).2.1
      (InsertionChainIndex.zero F))
  have : Nontrivial T.Q := T.completion.embedding_injective.nontrivial
  obtain ⟨K, hcount, q, _hcompat, g, hg, a, ha, hzero, hturn⟩ :=
    exists_scheduledInsertionQuotient F T
  let B := (K.stage ⊤).Carrier
  have : Nontrivial B := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    exact (bot_ne_top : (⊥ : T.Q) ≠ ⊤)
      ((map_bot (q ⊤)).symm.trans ((congrArg (q ⊤) h).trans (map_top (q ⊤))))
  obtain ⟨j, hj, _⟩ := T.coproduct.isCoproduct.universal g
  have hcomm : (q ⊤).comp j = T.embedding := by
    obtain ⟨k, _hk, huniq⟩ := T.coproduct.isCoproduct.universal T.factorToQ
    apply (huniq _ ?_).trans (huniq T.embedding (fun _ ↦ rfl)).symm
    intro γ
    rw [BoundedLatticeHom.comp_assoc, hj, hg]
  obtain ⟨s, hs⟩ := exists_section_of_dense_lift T.completion (q ⊤) j hcomm
  obtain ⟨D, hDn, hDc, hDccc, p, e, hp, hkernel, _he⟩ :=
    exists_retraction_of_section (K.stage_ccc ⊤) (q ⊤) s hs
  refine ⟨B, inferInstance, inferInstance, K.stage_ccc ⊤,
    D, hDn, hDc, hDccc, p, hp, ?_, ?_⟩
  · rw [hkernel]
    exact isOrderDense_kernel_of_iSup_eq_top (q ⊤) a ha hzero
  · intro b hb hbp d hd f hf
    have hbq : q ⊤ b = ⊥ := by
      have : b ∈ booleanKernel (q ⊤) := by rw [← hkernel]; exact hbp
      exact this
    obtain ⟨γ, hγ⟩ := hturn b hb hbq
    have hno := hF K hcount γ
    rw [hγ] at hno
    have hx : ⊥ < e.symm d := by simpa using e.symm.strictMono hd
    obtain ⟨i, hi⟩ := T.exists_testAlgebra_embedding_interval γ (e.symm d) hx
    let ei : BooleanInterval (e.symm d) ≃o BooleanInterval d :=
      (e.Iic (e.symm d)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Iic (e.apply_symm_apply d)))
    let eiHom : BoundedLatticeHom (BooleanInterval (e.symm d)) (BooleanInterval d) := ei
    apply hno (f.comp (eiHom.comp i))
    intro x y hxy
    apply hi
    apply ei.injective
    exact hf hxy

end Paper
