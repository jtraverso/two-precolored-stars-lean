/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Twin

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*}

structure Band (K : Pole A B E) (s : Finset A) (t : Finset B) where
  x : Edges E
  y : Edges E
  z : Edges E
  w : Edges E
  xy : x ≠ y
  zw : z ≠ w
  out : ∀ e, K.a e ∈ inside s ∧ K.b e ∉ inside t ↔ e = x ∨ e = y
  inc : ∀ e, K.b e ∈ inside t ∧ K.a e ∉ inside s ↔ e = z ∨ e = w
  first : K.b x = none ↔ K.a z ≠ none
  second : K.b y = none ↔ K.a w ≠ none

variable {K : Pole A B E} {s : Finset A} {t : Finset B}

theorem left_missing [Fintype E] :
    ((hit K.a (inside s) \ hit K.b (inside t)).filter (fun e => K.b e = none)).card =
    (hit K.l s).card := by
  have he : (hit K.a (inside s) \ hit K.b (inside t)).filter (fun e => K.b e = none) =
      (hit K.l s).image (fun i => lStar (some i)) := by
    ext e
    rw [mem_filter]
    rcases e with d|((_|i)|j) <;> simp [Pole.a,Pole.b,lStar]
  rw [he,card_image_of_injective _ (by intro i j h; simpa [lStar] using h)]

theorem right_missing [Fintype E] :
    ((hit K.b (inside t) \ hit K.a (inside s)).filter (fun e => K.a e = none)).card =
    (hit K.r t).card := by
  have he : (hit K.b (inside t) \ hit K.a (inside s)).filter (fun e => K.a e = none) =
      (hit K.r t).image (fun i => rStar (some i)) := by
    ext e
    rw [mem_filter]
    rcases e with d|((_|i)|j) <;> simp [Pole.a,Pole.b,rStar]
  rw [he,card_image_of_injective _ (by intro i j h; simpa [rStar] using h)]

set_option maxHeartbeats 900000 in
theorem Shore.band [Fintype E] {l r a b : Nat} (d : K.Shore s t l r a b)
    (L : l+a=2) (R : r+b=2) (cut : a+b=2) : Nonempty (K.Band s t) := by
  have U := left_exits (K := K) (s := s) (t := t)
  have V := right_exits (K := K) (s := s) (t := t)
  rw [d.left,d.out,L] at U
  rw [d.right,d.back,R] at V
  obtain ⟨x,y,xy,h⟩ := card_eq_two.mp U
  obtain ⟨z,w,zw,k⟩ := card_eq_two.mp V
  have X (i) : K.a i ∈ inside s ∧ K.b i ∉ inside t ↔ i=x ∨ i=y := by
    simpa using (show i ∈ hit K.a (inside s) \ hit K.b (inside t) ↔ i=x ∨ i=y by rw [h,mem_insert,mem_singleton])
  have Z (i) : K.b i ∈ inside t ∧ K.a i ∉ inside s ↔ i=z ∨ i=w := by
    simpa using (show i ∈ hit K.b (inside t) \ hit K.a (inside s) ↔ i=z ∨ i=w by rw [k,mem_insert,mem_singleton])
  have H := left_missing (K := K) (s := s) (t := t)
  have J := right_missing (K := K) (s := s) (t := t)
  rw [h,d.left,card_filter,sum_insert (by simp [xy]),sum_singleton] at H
  rw [k,d.right,card_filter,sum_insert (by simp [zw]),sum_singleton] at J
  have choose : (K.b x = none ↔ K.a z ≠ none) ∧ (K.b y = none ↔ K.a w ≠ none) ∨
      (K.b x = none ↔ K.a w ≠ none) ∧ (K.b y = none ↔ K.a z ≠ none) := by
    split_ifs at H J <;> first | omega | tauto
  rcases choose with ⟨m,n⟩|⟨m,n⟩
  · exact ⟨⟨x,y,z,w,xy,zw,X,Z,m,n⟩⟩
  · exact ⟨⟨x,y,w,z,xy,zw.symm,X,fun e => (Z e).trans or_comm,m,n⟩⟩
end TwoStars.Pole
