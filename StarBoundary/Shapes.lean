/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Contract

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] (K : Pole A B E)

/-- Numbers of original ports on each side and the two directed cut sizes. -/
structure Shore (K : Pole A B E) (s : Finset A) (t : Finset B) (l r a b : Nat) : Prop where
  diff : ∃ x y, ¬ (x ∈ s ↔ y ∈ t)
  left : (hit K.l s).card = l
  right : (hit K.r t).card = r
  out : (hit K.left s \ hit K.right t).card = a
  back : (hit K.right t \ hit K.left s).card = b

omit [Fintype A] [Fintype B] in
theorem flip_cross {X Y : Type*} (f : E → X) (g : E → Y) [Fintype X] [Fintype Y]
    (s : Finset X) (t : Finset Y) :
    hit f sᶜ \ hit g tᶜ = hit g t \ hit f s := by
  ext
  simp [and_comm]

omit [Fintype A] [Fintype B] in
theorem ports_compl {X : Type*} [Fintype X] (f : I → X) (s : Finset X) :
    (hit f sᶜ).card = 3 - (hit f s).card := by
  have eq : hit f sᶜ = (hit f s)ᶜ := by ext; simp
  rw [eq,card_compl]
  simp [I]

theorem Shore.flip {K : Pole A B E} {s : Finset A} {t : Finset B} {l r a b : Nat}
    (d : K.Shore s t l r a b) : K.Shore sᶜ tᶜ (3-l) (3-r) b a := by
  obtain ⟨x,y,h⟩ := d.diff
  refine ⟨⟨x,y,by simp only [mem_compl]; tauto⟩,?_,?_,?_,?_⟩
  · rw [ports_compl,d.left]
  · rw [ports_compl,d.right]
  · rw [flip_cross,d.back]
  · rw [flip_cross,d.out]

theorem small_shore (hc : K.Connected) (h : ¬ K.Cut3) :
    ∃ s t l r a b, K.Shore s t l r a b ∧ l + r ≤ 3 ∧ 0 < a+b ∧ a+b ≤ 2 := by
  unfold Cut3 at h
  simp only [not_forall, Nat.not_le] at h
  obtain ⟨s,t,nd,lt⟩ := h
  let l := (hit K.l s).card
  let r := (hit K.r t).card
  let a := (hit K.left s \ hit K.right t).card
  let b := (hit K.right t \ hit K.left s).card
  have d : K.Shore s t l r a b := ⟨nd,rfl,rfl,rfl,rfl⟩
  have pos : 0 < a+b := by
    by_contra! z
    have ab : hit K.left s = hit K.right t := by
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show a = 0 by omega)))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show b = 0 by omega)))
    obtain ⟨x,y,neq⟩ := nd
    apply neq
    apply hc s t _ x y
    intro e
    simpa only [mem_hit] using (show e ∈ hit K.left s ↔ e ∈ hit K.right t by rw [ab])
  change a+b < 3 at lt
  by_cases sz : l+r ≤ 3
  · exact ⟨_,_,_,_,_,_,d,sz,pos,by omega⟩
  · exact ⟨_,_,_,_,_,_,d.flip,by omega,by omega,by omega⟩

set_option maxHeartbeats 1600000 in
omit [Fintype A] [Fintype B] in
theorem Shore.cases_small {K : Pole A B E} {s : Finset A} {t : Finset B} {l r a b : Nat}
    (d : K.Shore s t l r a b) (ha : Four K.a) (hb : Four K.b)
    (sz : l+r ≤ 3) (pos : 0 < a+b) (tiny : a+b ≤ 2) :
    (l+a = 1 ∧ r+b = 1) ∨
    (l=3 ∧ r=0 ∧ a=1 ∧ b=0) ∨ (l=0 ∧ r=3 ∧ a=0 ∧ b=1) ∨
    (l=2 ∧ r=1 ∧ a=0 ∧ b=1) ∨ (l=1 ∧ r=2 ∧ a=1 ∧ b=0) ∨
    (l+r=2 ∧ a+b=2 ∧ l+a=2 ∧ r+b=2) ∨
    (l=2 ∧ r=0 ∧ a=2 ∧ b=0) ∨ (l=0 ∧ r=2 ∧ a=0 ∧ b=2) := by
  have h := K.cut_balance ha hb s t
  rw [d.left,d.right,d.out,d.back] at h
  by_cases m : l+a = r+b
  · rcases show l+a=1 ∨ l+a=2 by omega with e|e
    · exact .inl ⟨e,m.symm.trans e⟩
    by_cases n : a+b=2
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,n,e,m.symm.trans e⟩)))))
    by_cases z : a=0
    · exact .inr (.inr (.inr (.inl ⟨by omega,by omega,z,by omega⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega,by omega⟩))))
  · have gap : l+a=4 ∧ r+b=0 ∨ l+a=0 ∧ r+b=4 := by omega
    rcases gap with g|g
    · by_cases z : a=1
      · exact .inr (.inl ⟨by omega,by omega,z,by omega⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega,by omega⟩))))))
    · by_cases z : b=1
      · exact .inr (.inr (.inl ⟨by omega,by omega,by omega,z⟩))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega,by omega⟩))))))

end TwoStars.Pole
