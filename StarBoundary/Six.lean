/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.CutData

@[expose] public section

namespace TwoStars.Pole
open Finset GalvinMultigraph
open scoped Classical
variable {A B E : Type*}

/-- The spare color on the diagonal and the remaining color off it.
The two added indices stand for the centers of the stars. -/
def square : Option I → Option I → Fin 4
  | none, none => 3
  | none, some i | some i, none => i.castSucc
  | some i, some j => if i = j then 3 else ⟨3-i.val-j.val,by omega⟩

theorem square_unique : ∀ i j k : Option I,
    (square i j = square i k → j = k) ∧ (square j i = square k i → j = k) := by
  decide +kernel

variable [Fintype E] (K : Pole A B E)

theorem six_simple (ha : Four K.a) (hb : Four K.b) (h : K.Cut3)
    (sl : Function.Surjective K.l) (sr : Function.Surjective K.r) :
    Function.Injective (fun e => (K.a e,K.b e)) := by
  have small (x : A) (y : B) : (K.bundle x y).card ≤ 1 := by
    obtain ⟨i,hi⟩ := sl x
    obtain ⟨j,hj⟩ := sr y
    have l : 0 < (hit K.l {x}).card := card_pos.mpr ⟨i,by simp [hi]⟩
    have r : 0 < (hit K.r {y}).card := card_pos.mpr ⟨j,by simp [hj]⟩
    have := K.pair_count ha hb h x y
    omega
  have inj (e f : E) (x : K.left e = K.left f) (y : K.right e = K.right f) : e = f :=
    card_le_one_iff.mp (small (K.left f) (K.right f))
      (show e ∈ K.bundle (K.left f) (K.right f) by simp [bundle,x,y])
      (show f ∈ K.bundle (K.left f) (K.right f) by simp [bundle])
  obtain ⟨il,ir⟩ := K.distinct_ports ha hb h
  rintro (e|((_|i)|j)) (f|((_|k)|l)) he <;> simp [a,b] at he ⊢
  · exact inj _ _ he.1 he.2
  · exact il he
  · exact ir he

theorem six_all [Fintype A] [Fintype B] (ha : Four K.a) (hb : Four K.b) (h : K.Cut3)
    (n : Fintype.card A + Fintype.card B = 6) (p : Order) : K.Realizes p := by
  have sz := K.side_sizes ha hb
  have al : Fintype.card I = Fintype.card A := by simp only [I,Fintype.card_fin]; omega
  have ar : Fintype.card I = Fintype.card B := al.trans sz
  obtain ⟨il,ir⟩ := K.distinct_ports ha hb h
  let L := Equiv.ofBijective K.l ⟨il,(Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq al)).mp il⟩
  let R := Equiv.ofBijective K.r ⟨ir,(Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq ar)).mp ir⟩
  let P := Equiv.ofBijective (act p) ⟨fun _ _ => (acts_bijectively p).1 _ _,(acts_bijectively p).2⟩
  let u := L.symm.optionCongr
  let v := (R.symm.trans P.symm).optionCongr
  have inj := K.six_simple ha hb h L.surjective R.surjective
  refine ⟨fun e => square (u (K.a e)) (v (K.b e)),?_,?_⟩
  · intro e f ne adj eq
    apply ne
    apply inj
    change square (u (K.a e)) (v (K.b e)) = square (u (K.a f)) (v (K.b f)) at eq
    rcases adj with x|y
    · rw [x] at eq
      exact Prod.ext x (v.injective ((square_unique _ _ _).1 eq))
    · rw [y] at eq
      exact Prod.ext (u.injective ((square_unique _ _ _).2 eq)) y
  · intro i
    change square (some (L.symm (L i))) none = square none (some (P.symm (R.symm (R (P i)))))
    simp [square]

theorem six_avoidance [Fintype A] [Fintype B] (ha : Four K.a) (hb : Four K.b) (h : K.Cut3)
    (n : Fintype.card A + Fintype.card B = 6) : K.PairAvoidance := by
  intro p
  have other : ∀ p : Order, ∃ q : Order, ∀ i, act q i ≠ act p i := by decide +kernel
  obtain ⟨q,nq⟩ := other p
  obtain ⟨c,hc,hq⟩ := K.six_all ha hb h n q
  refine ⟨c,hc,fun i he => nq i (Option.some.inj ((K.stars hc).2.1 ?_))⟩
  exact (hq i).symm.trans he
end TwoStars.Pole
