import Paper.Tree.FiniteControl
import Paper.Tree.QFTypeCardinality
import Paper.Tree.TypeFromSingletonsOver
import Paper.SetTheory.CardinalParameters
import Paper.Cardinal.Bounds

/-!
# Counting short-tuple types over a support cut

Source: Lemma 4.15, pages 30–31 of `literature/nonfree_tree_algebra_lecture.pdf`.
Tuples are drawn from the entire omitted stationary tree, and their types use every node
of the cut as a named parameter. The ordinal length is retained in a dependent pair so
types with different slot sets are counted together without identifying their lengths.
-/

namespace Paper

universe u

/-- There are at most `theta` realized pairs of short-tuple lengths and types over a cut.
Source: Lemma 4.15, pages 30–31 of `literature/nonfree_tree_algebra_lecture.pdf`.

The domain is `ShortTuple J.Node`, so each tuple has an ordinal length strictly below
the continuum and arbitrary entries in the full tree `J`. Its entries need not belong
to `K`. The dependent pair retains the actual ordinal length, and `Set.range` counts
only the length/type pairs that these tuples realize. The cardinal lift transports the
paper's `theta` to the universe of the literal ordinal-node representation.

Proof: Fix `rho < c` and write `K = J_gamma[beta]`. Associate to a tuple two records:
the family, indexed by `rho`, of its realized singleton types over `K`, and its full
parameter-free quantifier-free type. These records determine its type over `K`.
Indeed, each term starts at one tuple name, one parameter name or the root and applies
only unary restrictions. Each atom compares at most two such terms. An atom using a
tuple name and a parameter name therefore uses just one tuple position, and its answer
is recorded by the singleton type at that position, after relabeling that position as
the unique singleton slot. An atom with no parameters is recorded by the parameter-free
type of the tuple. An atom with no tuple names has an answer fixed by the named nodes
and the root. These cases exhaust the atoms, including root-only tests, equality and
either argument order. Consequently equal records give equal atomic answers, and
Proposition 3.7 gives equality of the full quantifier-free types over `K`.

By the singleton-type conclusion of Lemma 4.14, the set of realized singleton types
over `K`, for nodes anywhere in `J`, has cardinality at most `theta`. Thus the first
record has at most `theta ^ |rho| ≤ theta ^ c = theta` values; the final identity is
Lemma 4.5. This argument allows repeated tuple entries, since it records an arbitrary
family rather than an injection or a set of singleton types.

For the second record put `mu = max(aleph0, |rho|)`. The tree language has countably
many function and relation symbols: a root, restrictions indexed by a natural number
and a choice below three, natural-indexed levels and prefix tests, and the remaining
fixed predicates. Together with `rho` slot names and finitely many syntactic markers,
these form an alphabet of size at most `mu`. Every parameter-free atomic formula is
a finite string over this alphabet. Since `mu` is infinite, each finite power of `mu`
is at most `mu` and the countable union of these powers is at most `mu`. There are
therefore at most `mu` atomic formulas. A truth record is a subset of this set, so
there are at most `2 ^ mu ≤ 2 ^ c = theta` records, using `mu ≤ c`. Proposition 3.7
says the atomic truth record determines the whole parameter-free quantifier-free type.

For each realized type at this fixed length, choose a realizing tuple and assign its
two records. If two assigned records coincide, the first paragraph shows their types
coincide, so this assignment is injective. The number of types at that length is at
most `theta * theta = theta`. There are `c` ordinals below the initial ordinal of
the continuum. Summing the bound over these lengths gives at most
`c * theta * theta = theta`, since `c < theta` and `theta` is infinite. This counts
the dependent length/type pairs in the displayed range. For the empty length the first
record is the unique empty family and parameter-only tests are fixed; the same bound
still applies. All bounds transport along cardinal lift to the node universe.
-/
theorem omittedTree_shortTuple_type_count (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (hθ : (Cardinals.theta.{u}).ord ≤ β)
    (hβ : β < (Cardinals.lam.{u}).ord) :
    let J := omittedStationaryTree γ
    let K : Set J.Node := omittedTreeCut γ β
    Cardinal.mk (Set.range (fun a : ShortTuple.{u, u + 1} J.Node ↦
      (⟨a.length, Tree.qftpOver a.entries K⟩ :
        Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K))) ≤
      Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := by
  classical
  dsimp
  let J := omittedStationaryTree γ
  let K : Set J.Node := omittedTreeCut γ β
  let C := Cardinal.continuum.{u}.ord.ToType
  let S : Type (u+1) := Set.range (fun w : J.Node ↦ Tree.qftpOver (fun _ : Unit ↦ w) K)
  let T : Type u := Tree.QFType C Empty
  let R : Type (u+1) := C × (C → S) × T
  have hC : Cardinal.mk C = Cardinal.continuum.{u} := Cardinal.mk_ord_toType _
  have hsingle : Cardinal.mk S ≤ Cardinal.lift.{u+1} (Cardinals.theta.{u}) := by
    exact (omittedTree_finite_control.{u,u} γ β hθ hβ.le).2 hβ
  have hT : Cardinal.mk T ≤ Cardinals.theta.{u} := by
    change Cardinal.mk (Tree.QFType C Empty) ≤ Cardinals.theta
    apply Tree.qfType_card_le_theta C
    simp [C]
  let emb : ∀ a : ShortTuple.{u,u+1} J.Node, a.length.ToType → C := fun a i ↦
    Ordinal.ToType.mk ⟨(i.toOrd : Ordinal), lt_trans i.toOrd.property a.length_lt⟩
  have emb_inj : ∀ a (i j : a.length.ToType), emb a i = emb a j → i = j := by
    intro a i j hij
    have hsub := (Ordinal.ToType.mk (o := Cardinal.continuum.{u}.ord)).injective hij
    have hval : (i.toOrd : Ordinal) = (j.toOrd : Ordinal) :=
      congrArg (fun x : Set.Iio (Cardinal.continuum.{u}.ord) => (x : Ordinal)) hsub
    have hord : i.toOrd = j.toOrd := Subtype.ext hval
    have hout := congrArg (Ordinal.ToType.mk (o := a.length)) hord
    simpa using (Ordinal.ToType.mk (o := a.length)).injective hout
  let enc : ∀ a : ShortTuple.{u,u+1} J.Node, C → J.Node := fun a k ↦
    if h : ∃ i, emb a i = k then a.entries (Classical.choose h) else J.root
  have enc_at : ∀ a (i : a.length.ToType), enc a (emb a i) = a.entries i := by
    intro a i
    unfold enc
    split
    · rename_i h
      congr 1
      apply emb_inj a
      exact Classical.choose_spec h
    · rename_i h
      exact False.elim (h ⟨i, rfl⟩)
  let rf : ShortTuple.{u,u+1} J.Node → R := fun a ↦
    (Ordinal.ToType.mk ⟨a.length, a.length_lt⟩,
      ((fun k ↦ ⟨Tree.qftpOver (fun _ : Unit ↦ enc a k) K,
        ⟨enc a k, rfl⟩⟩), Tree.qftp (enc a)))
  have hR : Cardinal.mk R ≤ Cardinal.lift.{u+1} (Cardinals.theta.{u}) := by
    let c : Cardinal.{u} := Cardinal.continuum
    let θ : Cardinal.{u} := Cardinals.theta
    have hc : Cardinal.aleph0 ≤ c := (Cardinal.cantor Cardinal.aleph0).le
    have hθc : Cardinal.aleph0 ≤ θ := hc.trans (Cardinal.cantor c).le
    have hpow : θ ^ c = θ := by
      simpa [c, θ, Paper.Cardinals.theta, Paper.Cardinals.c] using cardinal_bounds.2.1
    have hfun : Cardinal.mk (C → S) ≤ Cardinal.lift.{u+1} θ := by
      rw [Cardinal.mk_arrow]
      have hS' : Cardinal.lift.{u,u+1} (Cardinal.mk S) ≤ Cardinal.lift.{u+1} θ := by
        rw [← Cardinal.lift_umax, Cardinal.lift_id]
        exact hsingle
      have hp : (Cardinal.lift.{u,u+1} (Cardinal.mk S)) ^
            (Cardinal.lift.{u+1,u} (Cardinal.mk C)) ≤
          (Cardinal.lift.{u+1,u} θ) ^ (Cardinal.lift.{u+1,u} c) := by
        exact (Cardinal.power_le_power_right hS').trans
          (Cardinal.power_le_power_left (by simpa using ne_of_gt (Cardinal.aleph0_pos.trans_le hθc))
            (Cardinal.lift_le.2 (hC ▸ le_rfl)))
      have heq : (Cardinal.lift.{u+1,u} θ) ^ (Cardinal.lift.{u+1,u} c) =
          Cardinal.lift.{u+1,u} θ := by rw [← Cardinal.lift_power, hpow]
      exact hp.trans_eq heq
    have hprod : Cardinal.mk ((C → S) × T) ≤ Cardinal.lift.{u+1} θ := by
      rw [Cardinal.mk_prod]
      have hfun' : Cardinal.lift.{u,u+1} (Cardinal.mk (C → S)) ≤ Cardinal.lift.{u+1,u} θ := by
        rw [← Cardinal.lift_umax, Cardinal.lift_id]
        exact hfun
      have ht : Cardinal.lift.{u+1,u} (Cardinal.mk T) ≤ Cardinal.lift.{u+1,u} θ :=
        Cardinal.lift_le.2 hT
      have hm : Cardinal.lift.{u+1,u} θ * Cardinal.lift.{u+1,u} θ = Cardinal.lift.{u+1,u} θ := by
        apply Cardinal.mul_eq_self
        exact (Cardinal.aleph0_le_lift).2 hθc
      simpa using (mul_le_mul' hfun' ht).trans_eq hm
    rw [Cardinal.mk_prod]
    have hc' : Cardinal.lift.{u+1,u} (Cardinal.mk C) ≤ Cardinal.lift.{u+1,u} θ :=
      Cardinal.lift_le.2 (hC ▸ le_trans (by exact le_rfl) (Cardinal.cantor c).le)
    have hm : Cardinal.lift.{u+1,u} θ * Cardinal.lift.{u+1,u} θ = Cardinal.lift.{u+1,u} θ := by
      apply Cardinal.mul_eq_self
      exact (Cardinal.aleph0_le_lift).2 hθc
    simpa using (mul_le_mul' hc' hprod).trans_eq hm
  have hjoint : ∀ {ρ : Ordinal.{u}} (a a' : ρ.ToType → J.Node),
      Tree.qftp a = Tree.qftp a' →
      (∀ i, Tree.qftpOver (fun _ : Unit ↦ a i) K =
        Tree.qftpOver (fun _ : Unit ↦ a' i) K) →
      Tree.qftpOver a K = Tree.qftpOver a' K := by
    intro ρ a a' hbase hsingle
    exact Tree.qftpOver_of_singletons K a a' hbase hsingle
  let f : ShortTuple.{u,u+1} J.Node →
      Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K := fun a ↦ ⟨a.length, Tree.qftpOver a.entries K⟩
  let Y := Set.range f
  let g : Y → R := fun y ↦ rf (Classical.choose y.property)
  have hg : Function.Injective g := by
    intro y z hgz
    generalize ha : Classical.choose y.property = a
    generalize hb : Classical.choose z.property = b
    have hy : f a = y.val := by simpa [ha] using Classical.choose_spec y.property
    have hz : f b = z.val := by simpa [hb] using Classical.choose_spec z.property
    have hrf : rf a = rf b := by simpa [g, ha, hb] using hgz
    have hd : (Ordinal.ToType.mk ⟨a.length, a.length_lt⟩) =
        Ordinal.ToType.mk ⟨b.length, b.length_lt⟩ := congrArg Prod.fst hrf
    have hx : (⟨a.length, a.length_lt⟩ : Set.Iio (Cardinal.continuum.{u}.ord)) =
        ⟨b.length, b.length_lt⟩ :=
      (Ordinal.ToType.mk (o := Cardinal.continuum.{u}.ord)).injective hd
    have hlen : a.length = b.length := congrArg Subtype.val hx
    cases a with
    | mk al alt ae =>
      cases b with
      | mk bl blt be =>
        dsimp at hlen hrf hy hz ⊢
        cases hlen
        have hfunrec := congrArg (fun r : R => r.2.1) hrf
        have hqfrec := congrArg (fun r : R => r.2.2) hrf
        let aa : ShortTuple.{u,u+1} J.Node := ⟨al, alt, ae⟩
        let bb : ShortTuple.{u,u+1} J.Node := ⟨al, blt, be⟩
        have hfunentry : ∀ i : al.ToType,
            Tree.qftpOver (fun _ : Unit ↦ enc aa (emb aa i)) K =
              Tree.qftpOver (fun _ : Unit ↦ enc bb (emb aa i)) K := by
          intro i
          have hi := congrFun hfunrec (emb aa i)
          exact congrArg Subtype.val hi
        have hbaseq : Tree.qftp (enc aa) = Tree.qftp (enc bb) := hqfrec
        have hbaseq' : Tree.qftp aa.entries = Tree.qftp bb.entries := by
          have he : (((fun e : Empty ↦ e.elim) : Empty → J.Node) ∘
              ((fun x : Empty ↦ x.elim) : Empty → Empty)) =
              (fun p : Empty ↦ p.elim : Empty → J.Node) := by
            funext e
            exact e.elim
          have hleft : (enc aa ∘ emb aa : al.ToType → J.Node) = aa.entries := by
            funext i
            exact enc_at aa i
          have hright : (enc bb ∘ emb aa : al.ToType → J.Node) = bb.entries := by
            funext i
            have hemb : emb bb i = emb aa i := by rfl
            change enc bb (emb aa i) = bb.entries i
            rw [← hemb]
            exact enc_at bb i
          have hp := Tree.qftpWith_pullback_names (fun e : Empty ↦ e.elim)
            (fun e : Empty ↦ e.elim) (enc aa) (enc bb) (emb aa)
            (fun x : Empty ↦ x.elim) hbaseq
          rw [he, hleft, hright] at hp
          exact hp
        have htype : Tree.qftpOver aa.entries K = Tree.qftpOver bb.entries K := by
          apply hjoint aa.entries bb.entries hbaseq'
          intro i
          have hemb : emb bb i = emb aa i := by rfl
          have hi' : enc bb (emb aa i) = bb.entries i := by
            rw [← hemb]
            exact enc_at bb i
          simpa only [enc_at aa i, hi'] using hfunentry i
        have hsig : f aa = f bb := by
          dsimp [f, aa, bb]
          exact Sigma.ext
            (x := (⟨al, Tree.qftpOver ae K⟩ : Σ ρ : Ordinal, Tree.QFType ρ.ToType K))
            (y := (⟨al, Tree.qftpOver be K⟩ : Σ ρ : Ordinal, Tree.QFType ρ.ToType K))
            rfl (heq_of_eq htype)
        apply Subtype.ext
        exact hy.symm.trans (hsig.trans hz)
  have hY : Cardinal.mk Y ≤ Cardinal.mk R := Cardinal.mk_le_of_injective hg
  exact hY.trans hR

end Paper
