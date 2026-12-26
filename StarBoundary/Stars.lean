/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Counting
public import GalvinMultigraph.Main
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace TwoStars
open GalvinMultigraph
variable {A B E : Type*}

/-- The ordinary edges have distinct identifiers, even for parallel edges.
The six port maps need not be injective. -/
structure Pole (A B E : Type*) where
  left : E → A
  right : E → B
  l : I → A
  r : I → B

namespace Pole

abbrev Edges (E : Type*) := E ⊕ (Option I ⊕ I)

def a (K : Pole A B E) : Edges E → Option A
  | .inl e => some (K.left e)
  | .inr (.inl none) => none
  | .inr (.inl (some i)) => some (K.l i)
  | .inr (.inr _) => none

def b (K : Pole A B E) : Edges E → Option B
  | .inl e => some (K.right e)
  | .inr (.inl _) => none
  | .inr (.inr j) => some (K.r j)

def lStar (i : Option I) : Edges E := .inr (.inl i)
def rStar : Option I → Edges E
  | none => .inr (.inl none)
  | some i => .inr (.inr i)

variable (K : Pole A B E)

theorem stars {c : Edges E → Fin 4} (hc : Proper K.a K.b c) :
    Function.Bijective (fun i => c (lStar i)) ∧
    Function.Bijective (fun i => c (rStar i)) := by
  have hcard : Fintype.card (Option I) = Fintype.card (Fin 4) := by simp [I]
  have aux (f : Option I → Fin 4) (hi : Function.Injective f) : Function.Bijective f :=
    ⟨hi,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hi⟩
  constructor
  · apply aux
    intro i j he
    by_contra h
    exact hc (lStar i) (lStar j) (by simpa [lStar] using h) (.inr rfl) he
  · apply aux
    intro i j he
    by_contra h
    apply hc (rStar i) (rStar j) _ _ he
    · cases i <;> cases j <;> simp_all [rStar]
    · left; cases i <;> cases j <;> rfl

def Realizes (p : Order) : Prop :=
  ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧
    ∀ i : I, c (lStar (some i)) = c (rStar (some (act p i)))

/-- Normalizing the colors on the whole first star costs no relative orders. -/
theorem prescribe (p : Order) (h : K.Realizes p) (g : Option I ≃ Fin 4) :
    ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧
      (∀ i, c (lStar i) = g i) ∧
      ∀ i, c (rStar (some (act p i))) = g (some i) := by
  obtain ⟨c,hc,hm⟩ := h
  let f := Equiv.ofBijective _ (K.stars hc).1
  let rename := f.symm.trans g
  have he (i : Option I) : rename (c (lStar i)) = g i := by
    change g (f.symm (f i)) = _
    rw [f.symm_apply_apply]
  exact ⟨fun e => rename (c e),fun e e' hne hadj =>
    rename.injective.ne (hc _ _ hne hadj),he,fun i => (congrArg rename (hm i)).symm.trans (he _)⟩

theorem extract {c : Edges E → Fin 4} (hc : Proper K.a K.b c) :
    ∃ p : Order, ∀ i : I, c (lStar (some i)) = c (rStar (some (act p i))) := by
  obtain ⟨hl,hr⟩ := K.stars hc
  have hex (i : I) : ∃ j : I, c (lStar (some i)) = c (rStar (some j)) := by
    obtain ⟨_|j,hj⟩ := hr.2 (c (lStar (some i)))
    · have e : (none : Option I) = some i := hl.1 hj
      contradiction
    · exact ⟨j,hj.symm⟩
  choose f hf using hex
  have hi : Function.Injective f := by
    intro i j h
    apply Option.some.inj
    apply hl.1
    change c (lStar (some i)) = c (lStar (some j))
    rw [hf,hf,h]
  obtain ⟨p,h0,h1,h2⟩ := exhausts (f 0) (f 1) (f 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hfin : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨p,fun i => ?_⟩
  rcases hfin i with rfl|rfl|rfl
  · rw [h0]; exact hf _
  · rw [h1]; exact hf _
  · rw [h2]; exact hf _

/-- Baseline extension of the first star using the registered multigraph theorem. -/
theorem first_star [Fintype A] [Fintype B] [Finite E]
    (hd : maxDegree K.a K.b ≤ 4) (g : Option I ≃ Fin 4) :
    ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧ ∀ i, c (lStar i) = g i := by
  let _ := Fintype.ofFinite E
  obtain ⟨c,hc⟩ := (GalvinMultigraph.colorable_iff K.a K.b 4).mpr hd
  obtain ⟨p,hp⟩ := K.extract hc
  obtain ⟨d,h1,h2,_⟩ := K.prescribe p ⟨c,hc,hp⟩ g
  exact ⟨d,h1,h2⟩

def PairAvoidance : Prop :=
  ∀ p : Order, ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧
    ∀ i, c (lStar (some i)) ≠ c (rStar (some (act p i)))

theorem to_avoid (h : K.PairAvoidance) : Avoid K.Realizes := by
  intro p
  obtain ⟨c,hc,hd⟩ := h p
  obtain ⟨q,hq⟩ := K.extract hc
  refine ⟨q,⟨c,hc,hq⟩,?_⟩
  intro i e
  apply hd i
  rw [e,hq]

open Classical in
noncomputable def orders : Finset Order := Finset.univ.filter K.Realizes

@[simp] theorem mem_orders (p : Order) : p ∈ K.orders ↔ K.Realizes p := by
  classical
  simp [orders]

/-- Conditional counting conclusion. The graph proof of PairAvoidance is separate. -/
theorem count_of_avoidance (h : K.PairAvoidance) :
    4 ≤ K.orders.card ∧
    (K.orders.card = 4 ↔ ∃ i j, ∀ p ∈ K.orders, act p i ≠ j) ∧
    ((¬∃ i j, ∀ p ∈ K.orders, act p i ≠ j) → 5 ≤ K.orders.card) := by
  apply order_count
  simpa only [Avoid,mem_orders] using K.to_avoid h

end Pole
end TwoStars
