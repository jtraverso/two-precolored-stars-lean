/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Stars

@[expose] public section

namespace TwoStars
open GalvinMultigraph
variable {A B E : Type*}

/-- Every vertex is covered exactly once on the indicated side. -/
def Covers (f : E → A) (M : E → Prop) : Prop :=
  ∀ x, ∃! e, M e ∧ f e = x

def Four (f : E → A) : Prop := ∀ x, Nat.card {e // f e = x} = 4

private theorem color_covers [Finite E] (f : E → A) (h : Four f) (c : E → Fin 4)
    (hi : ∀ e e', e ≠ e' → f e = f e' → c e ≠ c e') (t : Fin 4) :
    Covers f (fun e => c e = t) := by
  classical
  intro x
  let _ := Fintype.ofFinite {e // f e = x}
  let g : {e // f e = x} → Fin 4 := fun e => c e.val
  have inj : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    exact hi u.val v.val hne (u.property.trans v.property.symm) huv
  have hc : Fintype.card {e // f e = x} = Fintype.card (Fin 4) := by
    simpa [Nat.card_eq_fintype_card] using h x
  obtain ⟨u,hu⟩ := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mp inj t
  refine ⟨u.val, ⟨hu,u.property⟩, ?_⟩
  rintro v ⟨hv,hx⟩
  exact congrArg Subtype.val (inj (a₁ := ⟨v,hx⟩) (a₂ := u) (hv.trans hu.symm))

private theorem residual [Finite E] (f : E → A) (h : Four f) (M : E → Prop)
    (hc : Covers f M) (x : A) :
    Nat.card {e : {e // ¬ M e} // f e.val = x} ≤ 3 := by
  classical
  let D := {e : {e // ¬ M e} // f e.val = x}
  let T := {e // f e = x}
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite T
  obtain ⟨y,⟨hy,he⟩,_⟩ := hc x
  let g : D → T := fun u => ⟨u.val.val,u.property⟩
  have hi : Function.Injective g := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) eq))
  have hn : (⟨y,he⟩ : T) ∉ Set.range g := by
    rintro ⟨u,e⟩
    have e' : u.val.val = y := congrArg Subtype.val e
    exact u.val.property (e'.symm ▸ hy)
  have ht := Fintype.card_lt_of_injective_of_notMem g hi hn
  have ht' : Nat.card D < Nat.card T := by simpa only [Nat.card_eq_fintype_card] using ht
  have eq : Nat.card T = 4 := h x
  change Nat.card D ≤ 3
  omega

/-- Factor a prescribed color out of a quartic bipartite multigraph.
The residual is colored through Palomar Galvin v2. -/
theorem extend_factor [Finite A] [Finite B] [Finite E] (a : E → A) (b : E → B)
    (ha : Four a) (hb : Four b) (M : E → Prop) (hA : Covers a M) (hB : Covers b M) :
    ∃ c : E → Fin 4, Proper a b c ∧ ∀ e, M e → c e = 0 := by
  classical
  obtain ⟨d,_,hd⟩ := galvin_of_degree_bound
    (fun e : {e // ¬ M e} => a e.val) (fun e => b e.val) 3
    (residual a ha M hA) (residual b hb M hB)
    (fun _ => (Finset.univ : Finset (Fin 3))) (by simp)
  let c : E → Fin 4 := fun e => if h : M e then 0 else (d ⟨e,h⟩).succ
  refine ⟨c,?_,fun e he => by simp [c,he]⟩
  intro e f ne meet
  by_cases he : M e
  · by_cases hf : M f
    · exfalso
      apply ne
      rcases meet with h|h
      · exact (hA _).unique ⟨he,h⟩ ⟨hf,rfl⟩
      · exact (hB _).unique ⟨he,h⟩ ⟨hf,rfl⟩
    · simp only [c,dite_eq_left he,dite_eq_right hf]
      exact (Fin.succ_ne_zero _).symm
  · by_cases hf : M f
    · simp [c,he,hf]
    · have nd := hd ⟨e,he⟩ ⟨f,hf⟩ (fun eq => ne (congrArg Subtype.val eq)) meet
      simpa [c,he,hf] using nd

namespace Pole

/-- On the capped graph the matching consists of the two prescribed spokes
and a matching of the ordinary interior after deleting their endpoints. -/
theorem single_entry [Finite A] [Finite B] [Finite E] (K : Pole A B E)
    (ha : Four K.a) (hb : Four K.b) (i j : I) :
    (∃ p, K.Realizes p ∧ act p i = j) ↔
    ∃ M : Edges E → Prop, Covers K.a M ∧ Covers K.b M ∧
      M (lStar (some i)) ∧ M (rStar (some j)) := by
  let _ := Fintype.ofFinite E
  constructor
  · rintro ⟨p,⟨c,hc,eq⟩,rfl⟩
    exact ⟨fun e => c e = c (lStar (some i)),
      color_covers _ ha c (fun e f ne h => hc e f ne (.inl h)) _,
      color_covers _ hb c (fun e f ne h => hc e f ne (.inr h)) _, rfl, (eq i).symm⟩
  · rintro ⟨M,hA,hB,hl,hr⟩
    obtain ⟨c,hc,h0⟩ := extend_factor _ _ ha hb M hA hB
    obtain ⟨p,hp⟩ := K.extract hc
    refine ⟨p,⟨c,hc,hp⟩,?_⟩
    apply Option.some.inj
    apply (K.stars hc).2.1
    exact (hp i).symm.trans ((h0 _ hl).trans (h0 _ hr).symm)

/-- A graph-level reduction of the four-order equality to failure of
one specified pair of spokes to lie in a common perfect matching.
The independent small-cut and switch proof is needed to discharge h. -/
theorem four_iff_missing_factor [Finite A] [Finite B] [Finite E] (K : Pole A B E)
    (ha : Four K.a) (hb : Four K.b) (h : K.PairAvoidance) :
    K.orders.card = 4 ↔ ∃ i j : I, ¬ ∃ M : Edges E → Prop,
      Covers K.a M ∧ Covers K.b M ∧ M (lStar (some i)) ∧ M (rStar (some j)) := by
  rw [(K.count_of_avoidance h).2.1]
  constructor
  · rintro ⟨i,j,absent⟩
    refine ⟨i,j,fun hm => ?_⟩
    obtain ⟨p,hp,e⟩ := (K.single_entry ha hb i j).mpr hm
    exact absent p ((K.mem_orders p).mpr hp) e
  · rintro ⟨i,j,bad⟩
    exact ⟨i,j,fun p hp e =>
      bad ((K.single_entry ha hb i j).mp ⟨p,(K.mem_orders p).mp hp,e⟩)⟩

end Pole
end TwoStars
