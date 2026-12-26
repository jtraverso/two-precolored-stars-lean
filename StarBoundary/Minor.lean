/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.FourClose
public import StarBoundary.Turn

@[expose] public section

namespace TwoStars.Pole.Band
open Finset
open scoped Classical
universe u v w
variable {A : Type u} {B : Type v} {E : Type w} [Fintype A] [Fintype B] [Fintype E]
variable {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Band s t)

theorem minor_connected (two : K.Cut2)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 2) :
    d.wire.minor.Connected := by
  intro S T same x y
  let u := S.image Subtype.val
  let v := T.image Subtype.val
  have agree (e) (l : K.left e ∈ sᶜ) (r : K.right e ∈ tᶜ) :
      K.left e ∈ u ↔ K.right e ∈ v := by
    have a : K.a (.inl e) ∉ inside s := mt is_in.mp (mem_compl.mp l)
    have b : K.b (.inl e) ∉ inside t := mt is_in.mp (mem_compl.mp r)
    have stay : d.wire.flip (.inl e) = .inl e := (d.stay (iff_of_false a b)).1
    let k : d.wire.Ext := ⟨.inl e,a,by simp [Pole.a],by rw [stay]; simp [Pole.b]⟩
    have le : (d.wire.minor.left k).val = K.left e := Option.some.inj (d.wire.ends (.inl k)).1
    have re : (d.wire.minor.right k).val = K.right e := by
      have h : some (d.wire.minor.right k).val = K.b (d.wire.flip (.inl e)) := (d.wire.ends (.inl k)).2
      rw [stay] at h
      exact Option.some.inj h
    rw [← le,← re]
    simpa [u,v,← Subtype.ext_iff] using same k
  have out : ∃ i, i ∉ sᶜ := by
    obtain ⟨i,h,_⟩ := mem_image.mp d.X.1
    exact ⟨i,by simpa using h⟩
  have cut' : (hit K.left sᶜ \ hit K.right tᶜ).card + (hit K.right tᶜ \ hit K.left sᶜ).card = 2 := by
    rw [flip_cross,flip_cross,Nat.add_comm]; exact cut
  have h := shore_connected two cut' out u v agree x.val y.val
    (mem_compl.mpr x.property) (mem_compl.mpr y.property)
  simpa [u,v,← Subtype.ext_iff] using h

theorem minor_avoid (two : K.Cut2) (ha : Four K.a) (hb : Four K.b)
    (diff : ∃ x y, ¬ (x ∈ s ↔ y ∈ t))
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 2)
    (ih : Bound.{u,v,w} (Fintype.card A + Fintype.card B)) :
    d.wire.minor.PairAvoidance := by
  obtain ⟨l,r⟩ := d.wire.degrees ha hb
  exact ih d.wire.minor (decreases diff) l r (d.minor_connected two cut)

end TwoStars.Pole.Band
