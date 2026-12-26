/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Paste
public import StarBoundary.FourClose

@[expose] public section

namespace TwoStars.Pole.Band
open GalvinMultigraph TwoStars.Paths Finset
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable {K : Pole A B E} {s : Finset A} {t : Finset B} {d : K.Band s t}
variable {p : Order} {h : Edges E → Color}

omit [Fintype A] [Fintype B] [Fintype E] in
theorem Outside.opposite (o : d.Outside p h) (eq : h d.z = h d.w) :
    (K.b d.x = none ∧ K.b d.y ≠ none ∧ K.a d.z ≠ none ∧ K.a d.w = none) ∨
    (K.b d.x ≠ none ∧ K.b d.y = none ∧ K.a d.z = none ∧ K.a d.w ≠ none) := by
  have diff : ¬ (K.a d.z = none ∧ K.a d.w = none) := fun k =>
    d.zw (o.left _ _ (k.1.trans k.2.symm) d.W.2 eq)
  have diff' : ¬ (K.b d.x = none ∧ K.b d.y = none) := fun k =>
    d.xy (o.right _ _ (k.1.trans k.2.symm) d.Y.2 (by rw [d.px,d.py,eq]))
  have a := d.first
  have b := d.second
  tauto

omit [Fintype A] [Fintype B] [Fintype E] in
theorem Outside.spare (o : d.Outside p h) (eq : h d.z = h d.w) :
    h (lStar none) ≠ h d.w ∧
    ∀ e, K.a e ∉ inside s → K.b e ∉ inside t → e ≠ lStar none →
    (K.a e = none ∨ K.b e = none) →
    Equiv.swap (h d.w) (h (lStar none)) (h e) = h e := by
  have ends : ∃ i j, K.a i = none ∧ K.b i ∈ inside t ∧ h i = h d.w ∧
      K.b j = none ∧ K.a j ∈ inside s ∧ h (d.perm j) = h d.w := by
    rcases o.opposite eq with ⟨x,_,_,w⟩|⟨_,y,z,_⟩
    · exact ⟨d.w,d.x,w,d.W.1,rfl,x,d.X.1,by rw [d.px,eq]⟩
    · exact ⟨d.z,d.y,z,d.Z.1,eq,y,d.Y.1,by rw [d.py]⟩
  obtain ⟨i,j,A,B,H,C,D,J⟩ := ends
  have center : d.perm (lStar none) = lStar none := d.wire.center
  have l (e) (n : K.a e = none) (m : K.b e ∉ inside t) : h e ≠ h d.w := by
    intro he
    have z := o.left i e (A.trans n.symm) (by rw [n]; exact not_in s) (H.trans he.symm)
    exact m (z ▸ B)
  refine ⟨l _ rfl (not_in _),?_⟩
  intro e a b n z
  have fixed := (d.stay (iff_of_false a b)).1
  apply Equiv.swap_apply_of_ne_of_ne
  · rcases z with u|u
    · exact l _ u b
    · intro he
      have g := o.right j e (C.trans u.symm) b (by rw [J,fixed,he])
      exact a (g ▸ D)
  · intro he
    rcases z with u|u
    · exact n (o.left e (lStar none) u (not_in s) he)
    · exact n (o.right e (lStar none) u (not_in t) (by rw [fixed,center,he]))

/- When both cut colors agree, route the old ports to each other
and the cut edges to each other. A common permutation at both centers
keeps the relative order prescribed by the outside. -/
set_option maxHeartbeats 1100000 in
theorem Outside.complete (o : d.Outside p h) (ha : Four K.a) (hb : Four K.b) (two : K.Cut2)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 2)
    (outside : ∃ x, x ∉ s) :
    ∃ g : Edges E → Color, Proper K.a K.b g ∧ ∀ i, g (lStar (some i)) ≠ g (rStar (some (act p i))) := by
  have stay (e : E) (l : K.left e ∈ s) (r : K.right e ∈ t) :
      d.perm (.inl e) = .inl e ∧ d.cross (.inl e) = .inl e :=
    d.stay (iff_of_true (is_in.mpr l) (is_in.mpr r))
  by_cases eq : h d.z = h d.w
  · let γ := h (lStar none)
    obtain ⟨diff,keep⟩ := o.spare eq
    change γ ≠ h d.w at diff
    let π := Equiv.swap (h d.w) γ
    let a := if K.b d.x = none then γ else h d.w
    let b := if K.b d.y = none then γ else h d.w
    have op := o.opposite eq
    have ab : a ≠ b := by
      rcases op with ⟨u,v,_⟩|⟨u,v,_⟩ <;> simp [a,b,u,v,diff,diff.symm]
    obtain ⟨c,hc,X,Y⟩ := close_four ha hb two cut outside d.cross
      (fun e l r => (stay e l r).2) d.x d.y d.xy d.X.1 d.X.2 d.Y.2 (by rw [d.cx]; exact d.W.1) a b ab
    have inv : Function.Involutive d.cross := by
      intro e
      rcases d.cases_edge e with z|rfl|rfl|rfl|rfl
      · rw [(d.stay z).2,(d.stay z).2]
      all_goals simp
    apply o.paste d.cross inv (fun _ z => (d.stay z).2) π keep hc
    · rintro _ (rfl|rfl) <;> simp [X,Y,a,b,π,eq,γ]
    · rintro _ (rfl|rfl) <;> rcases op with ⟨u,v,m,n⟩|⟨u,v,m,n⟩ <;>
        simp [X,Y,a,b,π,eq,γ,u,v,m,n]
  · obtain ⟨c,hc,X,Y⟩ := close_four ha hb two cut outside d.perm
      (fun e l r => (stay e l r).1) d.x d.y d.xy d.X.1 d.X.2 d.Y.2 (by rw [d.px]; exact d.Z.1) _ _ eq
    apply o.paste d.perm d.wire.twist (fun _ z => (d.stay z).1) (Equiv.refl _) (by intros; rfl) hc
    · rintro _ (rfl|rfl) <;> simp [X,Y]
    · rintro _ (rfl|rfl) <;> simp [X,Y]
end TwoStars.Pole.Band
