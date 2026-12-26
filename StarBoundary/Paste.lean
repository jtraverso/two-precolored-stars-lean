/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Turn
public import StarBoundary.Rep

@[expose] public section

namespace TwoStars.Pole.Band
open GalvinMultigraph TwoStars.Paths Finset
open scoped Classical
variable {A B E : Type*} {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Band s t)

/-- Exterior colors are read at a left endpoint on e and at a right
endpoint on perm e. The center receives the common spare color. -/
structure Outside (p : Order) (h : Edges E → Color) : Prop where
  left : ∀ i j, K.a i = K.a j → K.a j ∉ inside s → h i = h j → i = j
  right : ∀ i j, K.b i = K.b j → K.b j ∉ inside t → h (d.perm i) = h (d.perm j) → i = j
  avoid : ∀ i, h (d.perm (lStar (some i))) ≠ h (rStar (some (act p i)))

theorem outside_color (h : d.wire.minor.PairAvoidance) (p : Order) :
    ∃ g, d.Outside p g := by
  obtain ⟨c,ok,ne⟩ := h p
  let w := d.wire
  refine ⟨c ∘ w.index,⟨?_,?_,?_⟩⟩
  · intro i j e y eq
    have x : K.a i ∉ inside s := by rw [e]; exact y
    have z := Wire.val_eq.mp ((w.index_left i x).trans (e.trans (w.index_left j y).symm))
    have a : w.index i = w.index j := Classical.byContradiction fun n => ok _ _ n (.inl z) eq
    exact (w.inverse i x).symm.trans ((congrArg w.rep a).trans (w.inverse j y))
  · intro i j e y eq
    have x : K.b i ∉ inside t := by rw [e]; exact y
    have z := Wire.val_eq.mp ((w.index_right i x).trans (e.trans (w.index_right j y).symm))
    have a : w.index (w.flip i) = w.index (w.flip j) :=
      Classical.byContradiction fun n => ok _ _ n (.inr z) eq
    have out (e) (u : K.b e ∉ inside t) : K.a (w.flip e) ∉ inside s :=
      mt (w.side _).mp (by rw [w.twist]; exact u)
    exact w.flip.injective ((w.inverse _ (out i x)).symm.trans
      ((congrArg w.rep a).trans (w.inverse _ (out j y))))
  · intro i
    have L : w.index (d.perm (lStar (some i))) = lStar (some i) := by
      apply w.rep_inj
      exact w.inverse (w.flip (lStar (some i))) (mt (w.side _).mp (by rw [w.twist]; exact not_in t))
    have R (j) : w.index (rStar (some j)) = rStar (some j) :=
      w.rep_inj (w.inverse (rStar (some j)) (not_in s))
    simp only [Function.comp_apply,L,R]
    exact ne i

variable {d} {p : Order} {h : Edges E → Color}

theorem Outside.paste (o : d.Outside p h)
    (ρ : Equiv.Perm (Edges E)) (inv : Function.Involutive ρ)
    (stay : ∀ e, (K.a e ∈ inside s ↔ K.b e ∈ inside t) → ρ e = e)
    (π : Equiv.Perm Color)
    (keep : ∀ e, K.a e ∉ inside s → K.b e ∉ inside t → e ≠ lStar none →
      (K.a e = none ∨ K.b e = none) → π (h e) = h e)
    {c : Edges E → Color} (hc : Proper K.a (K.b ∘ ρ) c)
    (out : ∀ e, (e = d.x ∨ e = d.y) → c e = if K.b e = none then π (h (d.perm e)) else h (d.perm e))
    (inc : ∀ e, (e = d.z ∨ e = d.w) → c (ρ e) = if K.a e = none then π (h e) else h e) :
    ∃ g : Edges E → Color, Proper K.a K.b g ∧ ∀ i, g (lStar (some i)) ≠ g (rStar (some (act p i))) := by
  let L (x : Option A) := if x = none then π else Equiv.refl Color
  let R (y : Option B) := if y = none then π else Equiv.refl Color
  let g := fun e => if K.a e ∈ inside s then c e else L (K.a e) (h e)
  have right (e) : g e = if K.b e ∈ inside t then c (ρ e) else R (K.b e) (h (d.perm e)) := by
    unfold g
    by_cases a : K.a e ∈ inside s <;> by_cases b : K.b e ∈ inside t
    · simp [a,b,stay e (iff_of_true a b)]
    · rw [ite_eq_left a,ite_eq_right b,out e ((d.out _).mp ⟨a,b⟩)]
      unfold R; split <;> rfl
    · rw [ite_eq_right a,ite_eq_left b,inc e ((d.inc _).mp ⟨b,a⟩)]
      unfold L; split <;> rfl
    · rw [ite_eq_right a,ite_eq_right b,(d.stay (iff_of_false a b)).1]
      rcases e with i|((_|i)|j) <;> simp [L,R,Pole.a,Pole.b]
      · exact (keep _ a b (by simp [lStar]) (.inr rfl)).symm
      · exact keep _ a b (by simp [lStar]) (.inl rfl)
  refine ⟨g,?_,fun i eq => o.avoid i (π.injective ?_)⟩
  · intro e f ne adj eq
    apply ne
    rcases adj with he|he
    · unfold g at eq
      rw [he] at eq
      split at eq
      · exact (ne (Classical.byContradiction fun n => hc _ _ n (.inl he) eq)).elim
      · rename_i m; exact o.left _ _ he m ((L _).injective eq)
    · rw [right,right,he] at eq
      split at eq
      · exact ρ.injective (Classical.byContradiction fun n => hc _ _ n
          (.inr (by simp only [Function.comp_apply,inv _,he])) eq)
      · rename_i m; exact o.right _ _ he m ((R _).injective eq)
  · rw [right] at eq
    simpa [g,L,R,lStar,rStar,Pole.a,Pole.b] using eq
end TwoStars.Pole.Band
