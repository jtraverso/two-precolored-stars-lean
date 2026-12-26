/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Orient

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
universe u v w
variable {A : Type u} {B : Type v} {E : Type w} [Fintype A] [Fintype B] [Fintype E]
variable {K : Pole A B E} {s : Finset A} {t : Finset B}

theorem Shore.straight (d : K.Shore s t 3 0 1 0) (ha : Four K.a) (hb : Four K.b) :
    K.PairAvoidance := by
  apply K.pure_avoidance ha hb s t
  · have top : hit K.l s = univ := eq_univ_of_card _ (d.left.trans (by simp [I]))
    intro i
    exact mem_hit.mp (by rw [top]; exact mem_univ i)
  · intro j h
    have hj : j ∈ hit K.r t := mem_hit.mpr h
    simp [card_eq_zero.mp d.right] at hj
  · rw [d.out,d.back]

theorem Shore.mixed (d : K.Shore s t 2 1 0 1) (ha : Four K.a) (hb : Four K.b)
    (hc : K.Connected) : K.PairAvoidance := by
  have low : (hit K.l s)ᶜ.card = 1 := by rw [card_compl,d.left]; simp [I]
  obtain ⟨i,hi⟩ := card_eq_one.mp low
  obtain ⟨j,hj⟩ := card_eq_one.mp d.right
  apply K.mixed_avoidance ha hb hc (i := i) (j := j)
  refine ⟨s,t,fun k => ?_,fun k => ?_,by rw [d.out,d.back]⟩
  · have z : k ∈ (hit K.l s)ᶜ ↔ k = i := by rw [hi,mem_singleton]
    simpa using not_congr z
  · have z : k ∈ hit K.r t ↔ k = j := by rw [hj,mem_singleton]
    simpa using z

/-- Precise remaining boundary patterns in a smallest obstruction. -/
def BalancedCut (K : Pole A B E) (m : Nat) : Prop :=
  ∃ s t l r a b, K.Shore s t l r a b ∧ l+a=m ∧ r+b=m ∧
    0 < a+b ∧ a+b ≤ 2 ∧ (m=2 → a+b=2)

theorem residual (K : Pole A B E) (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (ih : Bound.{u,v,w} (Fintype.card A + Fintype.card B)) (bad : ¬ K.PairAvoidance) :
    K.FreeEntries ∧ (K.BalancedCut 1 ∨ K.BalancedCut 2) := by
  have free := (K.free_or_mixed ha hb hc).resolve_right bad
  refine ⟨free,?_⟩
  have h : ¬ K.Cut3 := fun z => bad (K.cut3_induction ha hb z ih)
  obtain ⟨s,t,l,r,a,b,d,sz,pos,tiny⟩ := K.small_shore hc h
  rcases d.cases_small ha hb sz pos tiny with pair|p|p|p|p|four|p|p
  · exact .inl ⟨s,t,l,r,a,b,d,pair.1,pair.2,pos,tiny,by simp⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    exact (bad (d.straight ha hb)).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    exact (bad (Shore.straight d.flip ha hb)).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    exact (bad (d.mixed ha hb hc)).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    exact (bad (Shore.mixed d.flip ha hb hc)).elim
  · exact .inr ⟨s,t,l,r,a,b,d,four.2.2.1,four.2.2.2,pos,tiny,fun _ => four.2.1⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    exact (bad (d.only_left ha hb free)).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    exact (bad (d.only_right ha hb free)).elim

end TwoStars.Pole
