import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Zorn
import Paper.BooleanAlgebra.OneElementExtension

/-!
# Sikorski's extension theorem

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Theorem 6.11, pages 39--40.

The paper's Boolean homomorphisms are represented by `BoundedLatticeHom`. A Boolean
subalgebra is represented by `BooleanSubalgebra B`, and its carrier type is the
subtype on which the given homomorphism is defined.
-/

namespace Paper.BooleanAlgebra

private structure PE {B C : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    (A : BooleanSubalgebra B) (f : BoundedLatticeHom A C) where
  domain : BooleanSubalgebra B
  contains : A ≤ domain
  map : BoundedLatticeHom domain C
  agrees : map.comp (BooleanSubalgebra.inclusion contains) = f

private def PE.le {B C : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    {A : BooleanSubalgebra B} {f : BoundedLatticeHom A C}
    (x y : PE A f) : Prop :=
  ∃ h : x.domain ≤ y.domain,
    y.map.comp (BooleanSubalgebra.inclusion h) = x.map

private lemma PE.le_refl {B C : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    {A : BooleanSubalgebra B} {f : BoundedLatticeHom A C} (x : PE A f) :
    PE.le x x := by
  exact ⟨le_rfl, by simp⟩

private lemma PE.le_trans {B C : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    {A : BooleanSubalgebra B} {f : BoundedLatticeHom A C} {x y z : PE A f} :
    PE.le x y → PE.le y z → PE.le x z := by
  rintro ⟨hxy, hxy_map⟩ ⟨hyz, hyz_map⟩
  refine ⟨hxy.trans hyz, ?_⟩
  calc
    z.map.comp (BooleanSubalgebra.inclusion (hxy.trans hyz)) =
        (z.map.comp (BooleanSubalgebra.inclusion hyz)).comp
          (BooleanSubalgebra.inclusion hxy) := by
            apply BoundedLatticeHom.ext
            intro a
            rfl
    _ = y.map.comp (BooleanSubalgebra.inclusion hxy) := by rw [hyz_map]
    _ = x.map := hxy_map

private lemma PE.agree_of_le {B C : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    {A : BooleanSubalgebra B} {f : BoundedLatticeHom A C} {x y : PE A f}
    (hxy : PE.le x y) {u : B} (hux : u ∈ x.domain) (huy : u ∈ y.domain) :
    x.map ⟨u, hux⟩ = y.map ⟨u, huy⟩ := by
  rcases hxy with ⟨h, hm⟩
  have he := congrArg (fun k => k ⟨u, hux⟩) hm
  simpa using he.symm


private theorem chain_upper {B C : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    {A : BooleanSubalgebra B} {f : BoundedLatticeHom A C}
    (c : Set (PE A f)) (hc : IsChain PE.le c) (hne : c.Nonempty) :
    ∃ u : PE A f, ∀ x ∈ c, PE.le x u := by
  have hcomp (x y : PE A f) (hxc : x ∈ c) (hyc : y ∈ c) :
      PE.le x y ∨ PE.le y x := by
    by_cases hxy : x = y
    · exact Or.inl (hxy ▸ PE.le_refl y)
    · exact hc hxc hyc hxy
  let U : BooleanSubalgebra B :=
    { carrier := ⋃ x ∈ c, (x.domain : Set B)
      bot_mem' := by
        obtain ⟨x, hxc⟩ := hne
        exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxc, x.domain.bot_mem⟩⟩
      compl_mem' := by
        intro b hb
        rcases Set.mem_iUnion.1 hb with ⟨x, hb⟩
        rcases Set.mem_iUnion.1 hb with ⟨hxc, hbx⟩
        exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxc, x.domain.compl_mem hbx⟩⟩
      supClosed' := by
        intro u hu v hv
        rcases Set.mem_iUnion.1 hu with ⟨x, hu⟩
        rcases Set.mem_iUnion.1 hu with ⟨hxc, hux⟩
        rcases Set.mem_iUnion.1 hv with ⟨y, hv⟩
        rcases Set.mem_iUnion.1 hv with ⟨hyc, hyv⟩
        rcases hcomp x y hxc hyc with hxy | hyx
        · rcases hxy with ⟨hxy, -⟩
          exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyc, y.domain.sup_mem (hxy hux) hyv⟩⟩
        · rcases hyx with ⟨hyx, -⟩
          exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxc, x.domain.sup_mem hux (hyx hyv)⟩⟩
      infClosed' := by
        intro u hu v hv
        rcases Set.mem_iUnion.1 hu with ⟨x, hu⟩
        rcases Set.mem_iUnion.1 hu with ⟨hxc, hux⟩
        rcases Set.mem_iUnion.1 hv with ⟨y, hv⟩
        rcases Set.mem_iUnion.1 hv with ⟨hyc, hyv⟩
        rcases hcomp x y hxc hyc with hxy | hyx
        · rcases hxy with ⟨hxy, -⟩
          exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyc, y.domain.inf_mem (hxy hux) hyv⟩⟩
        · rcases hyx with ⟨hyx, -⟩
          exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxc, x.domain.inf_mem hux (hyx hyv)⟩⟩ }
  have hmem : ∀ u : U, ∃ x : PE A f, x ∈ c ∧ (u : B) ∈ x.domain := by
    intro u
    rcases Set.mem_iUnion.1 u.property with ⟨x, hu⟩
    rcases Set.mem_iUnion.1 hu with ⟨hxc, hux⟩
    exact ⟨x, hxc, hux⟩
  let sel : ∀ u : U, PE A f := fun u => Classical.choose (hmem u)
  have sel_mem (u : U) : sel u ∈ c := (Classical.choose_spec (hmem u)).1
  have sel_dom (u : U) : (u : B) ∈ (sel u).domain := (Classical.choose_spec (hmem u)).2
  let g : U → C := fun u => (sel u).map ⟨(u : B), sel_dom u⟩
  have g_eq (u : U) (x : PE A f) (hxc : x ∈ c) (hux : (u : B) ∈ x.domain) :
      g u = x.map ⟨(u : B), hux⟩ := by
    rcases hcomp (sel u) x (sel_mem u) hxc with h | h
    · exact PE.agree_of_le h (sel_dom u) hux
    · exact (PE.agree_of_le h hux (sel_dom u)).symm
  let G : BoundedLatticeHom U C :=
    { toFun := g
      map_bot' := by
        obtain ⟨x, hxc⟩ := hne
        rw [g_eq (⊥ : U) x hxc (by exact x.domain.bot_mem)]
        simp
      map_top' := by
        obtain ⟨x, hxc⟩ := hne
        rw [g_eq (⊤ : U) x hxc (by exact x.domain.top_mem)]
        simp
      map_sup' := by
        intro u v
        let x : PE A f := Classical.choose (hmem u)
        let y : PE A f := Classical.choose (hmem v)
        have hxc : x ∈ c := (Classical.choose_spec (hmem u)).1
        have hux : (u : B) ∈ x.domain := (Classical.choose_spec (hmem u)).2
        have hyc : y ∈ c := (Classical.choose_spec (hmem v)).1
        have hyv : (v : B) ∈ y.domain := (Classical.choose_spec (hmem v)).2
        rcases hcomp x y hxc hyc with hxy | hyx
        · rcases hxy with ⟨hxy, _⟩
          have huv : ((u : B) ⊔ (v : B)) ∈ y.domain := y.domain.sup_mem (hxy hux) hyv
          calc
            g (u ⊔ v) = y.map ⟨(u ⊔ v : U), huv⟩ := g_eq (u ⊔ v) y hyc huv
            _ = y.map (⟨(u : B), hxy hux⟩ ⊔ ⟨(v : B), hyv⟩) := by rfl
            _ = y.map ⟨(u : B), hxy hux⟩ ⊔ y.map ⟨(v : B), hyv⟩ := map_sup y.map _ _
            _ = g u ⊔ g v := by rw [g_eq u y hyc (hxy hux), g_eq v y hyc hyv]
        · rcases hyx with ⟨hyx, _⟩
          have huv : ((u : B) ⊔ (v : B)) ∈ x.domain := x.domain.sup_mem hux (hyx hyv)
          calc
            g (u ⊔ v) = x.map ⟨(u ⊔ v : U), huv⟩ := g_eq (u ⊔ v) x hxc huv
            _ = x.map (⟨(u : B), hux⟩ ⊔ ⟨(v : B), hyx hyv⟩) := by rfl
            _ = x.map ⟨(u : B), hux⟩ ⊔ x.map ⟨(v : B), hyx hyv⟩ := map_sup x.map _ _
            _ = g u ⊔ g v := by rw [g_eq u x hxc hux, g_eq v x hxc (hyx hyv)]
      map_inf' := by
        intro u v
        let x : PE A f := Classical.choose (hmem u)
        let y : PE A f := Classical.choose (hmem v)
        have hxc : x ∈ c := (Classical.choose_spec (hmem u)).1
        have hux : (u : B) ∈ x.domain := (Classical.choose_spec (hmem u)).2
        have hyc : y ∈ c := (Classical.choose_spec (hmem v)).1
        have hyv : (v : B) ∈ y.domain := (Classical.choose_spec (hmem v)).2
        rcases hcomp x y hxc hyc with hxy | hyx
        · rcases hxy with ⟨hxy, _⟩
          have huv : ((u : B) ⊓ (v : B)) ∈ y.domain := y.domain.inf_mem (hxy hux) hyv
          calc
            g (u ⊓ v) = y.map ⟨(u ⊓ v : U), huv⟩ := g_eq (u ⊓ v) y hyc huv
            _ = y.map (⟨(u : B), hxy hux⟩ ⊓ ⟨(v : B), hyv⟩) := by rfl
            _ = y.map ⟨(u : B), hxy hux⟩ ⊓ y.map ⟨(v : B), hyv⟩ := map_inf y.map _ _
            _ = g u ⊓ g v := by rw [g_eq u y hyc (hxy hux), g_eq v y hyc hyv]
        · rcases hyx with ⟨hyx, _⟩
          have huv : ((u : B) ⊓ (v : B)) ∈ x.domain := x.domain.inf_mem hux (hyx hyv)
          calc
            g (u ⊓ v) = x.map ⟨(u ⊓ v : U), huv⟩ := g_eq (u ⊓ v) x hxc huv
            _ = x.map (⟨(u : B), hux⟩ ⊓ ⟨(v : B), hyx hyv⟩) := by rfl
            _ = x.map ⟨(u : B), hux⟩ ⊓ x.map ⟨(v : B), hyx hyv⟩ := map_inf x.map _ _
            _ = g u ⊓ g v := by rw [g_eq u x hxc hux, g_eq v x hxc (hyx hyv)] }
  have hAU : A ≤ U := by
    intro a ha
    exact Set.mem_iUnion.2 ⟨Classical.choose hne, Set.mem_iUnion.2 ⟨(Classical.choose_spec hne),
      (Classical.choose hne).contains ha⟩⟩
  refine ⟨⟨U, hAU, G, ?_⟩, ?_⟩
  · apply BoundedLatticeHom.ext
    intro a
    let x : PE A f := Classical.choose hne
    have hxc : x ∈ c := Classical.choose_spec hne
    have hax : (a : B) ∈ x.domain := x.contains a.property
    change g (BooleanSubalgebra.inclusion hAU a) = f a
    rw [g_eq (BooleanSubalgebra.inclusion hAU a) x hxc hax]
    exact congrArg (fun k => k a) x.agrees
  · intro x hxc
    let hxu : x.domain ≤ U := by
      intro u hu
      exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxc, hu⟩⟩
    refine ⟨hxu, ?_⟩
    apply BoundedLatticeHom.ext
    intro u
    change g (BooleanSubalgebra.inclusion hxu u) = x.map u
    exact g_eq (BooleanSubalgebra.inclusion hxu u) x hxc u.property




/-- Sikorski's extension theorem for Boolean algebras.

If `A` is a Boolean subalgebra of `B`, `C` is complete, and `f : A -> C` is a Boolean
homomorphism, then `f` extends to a Boolean homomorphism on all of `B`. The extension
is only required to preserve the finite Boolean operations represented by
`BoundedLatticeHom`; no preservation of arbitrary joins is asserted.

Source: Theorem 6.11 and its proof in
`literature/nonfree_tree_algebra_lecture.pdf`, pages 39--40. The proof proceeds by
adjoining one element at a time and then applying Zorn's lemma. For an element `b` of
`B`, the subalgebra generated by `A` and `b` consists of the expressions
`(a₁ ∧ b) ∨ (a₀ ∧ ¬b)`. Put
`y = ⋁ {f a | a : A, a ≤ b}`. The inequalities
`f a ≤ f a'` whenever `a ≤ b ≤ a'` show that `y` is below every image `f a'` with
`b ≤ a'`. The formula
`(a₁ ∧ b) ∨ (a₀ ∧ ¬b) ↦ (f a₁ ∧ y) ∨ (f a₀ ∧ ¬y)`
is therefore well defined: coefficients that agree below `b` have images agreeing
after meeting `y`, and the analogous assertion holds below `¬b`. The two coordinate
maps into the relative intervals below `y` and `¬y` preserve the finite Boolean
operations, so their product gives the required extension on the generated subalgebra.

Finally, order all partial extensions by inclusion of their Boolean subalgebra domains.
The union of a chain is a subalgebra and the compatible union of the maps is a
homomorphism, because every finite Boolean calculation lies in one member of the
chain. Zorn's lemma gives a maximal partial extension. If its domain omitted `b : B`,
the one-element construction would extend it to the subalgebra generated by that
domain and `b`, contradicting maximality. Thus its domain is `B`, yielding the stated
extension.
-/
theorem sikorskiExtension {B C : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] (A : BooleanSubalgebra B)
    (f : BoundedLatticeHom A C) :
    ∃ F : BoundedLatticeHom B C, ∀ a : A, F (A.subtype a) = f a := by
  let e0 : PE A f :=
    { domain := A
      contains := le_rfl
      map := f
      agrees := by simp }
  have chain_bound : ∀ c : Set (PE A f), IsChain PE.le c →
      ∃ ub, ∀ a ∈ c, PE.le a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨e0, fun a ha => by simp at ha⟩
    · exact chain_upper c hc hne
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded chain_bound PE.le_trans
  have htop : m.domain = ⊤ := by
    by_contra hne
    have hb : ∃ b : B, b ∉ m.domain := by
      by_contra h
      have h_all : ∀ b : B, b ∈ m.domain := by
        intro b
        by_contra hb
        exact h ⟨b, hb⟩
      apply hne
      apply BooleanSubalgebra.ext
      intro b
      simp [h_all b]
    obtain ⟨b, hb⟩ := hb
    have he := Paper.oneElementExtension m.domain m.map b
    dsimp at he
    rcases he with ⟨hrepr, F, hF, hformula⟩
    let D : BooleanSubalgebra B := BooleanSubalgebra.closure ((m.domain : Set B) ∪ {b})
    let hD : m.domain ≤ D := fun a ha => BooleanSubalgebra.mem_closure_of_mem (Or.inl ha)
    let n : PE A f :=
      { domain := D
        contains := m.contains.trans hD
        map := F
        agrees := by
          calc
            F.comp (BooleanSubalgebra.inclusion (m.contains.trans hD)) =
                (F.comp (BooleanSubalgebra.inclusion hD)).comp
                  (BooleanSubalgebra.inclusion m.contains) := by
                    apply BoundedLatticeHom.ext
                    intro a
                    rfl
            _ = m.map.comp (BooleanSubalgebra.inclusion m.contains) := by rw [hF]
            _ = f := m.agrees }
    have hmn : PE.le m n := by
      exact ⟨hD, hF⟩
    have hnm : PE.le n m := hm n hmn
    rcases hnm with ⟨hback, hback_map⟩
    have hle : b ∈ m.domain := by
      have hbD : b ∈ n.domain := BooleanSubalgebra.mem_closure_of_mem (Or.inr rfl)
      exact hback hbD
    exact hb hle
  let i : BoundedLatticeHom B m.domain :=
    { toFun := fun b => ⟨b, by rw [htop]; exact Set.mem_univ _⟩
      map_bot' := by apply Subtype.ext; simp
      map_top' := by apply Subtype.ext; simp
      map_sup' := by intro b₁ b₂; apply Subtype.ext; rfl
      map_inf' := by intro b₁ b₂; apply Subtype.ext; rfl }
  let F : BoundedLatticeHom B C := m.map.comp i
  refine ⟨F, ?_⟩
  have hi : i.comp A.subtype = BooleanSubalgebra.inclusion m.contains := by
    apply BoundedLatticeHom.ext
    intro a
    rfl
  intro a
  change (m.map.comp (i.comp A.subtype)) a = f a
  rw [hi]
  exact congrArg (fun k => k a) m.agrees


end Paper.BooleanAlgebra
