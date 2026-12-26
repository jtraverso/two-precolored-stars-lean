/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Balance
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

namespace TwoStars.Five
open Finset Pole GalvinMultigraph
open scoped Classical

/-- A connected piece has five labeled positions on X and one on Y.
Ordinary edges have identifiers, and positions may coincide at a vertex. -/
structure Piece (X Y E : Type*) where
  left : E → X
  right : E → Y
  port : Fin 5 → X
  b : Y

variable {X Y E : Type*} (G : Piece X Y E)

abbrev Edge (E : Type*) := E ⊕ Fin 5

def a : Edge E → X := Sum.elim G.left G.port

def Connected : Prop :=
  ∀ (s : Finset X) (t : Finset Y), (∀ e, G.left e ∈ s ↔ G.right e ∈ t) →
    ∀ x y, x ∈ s ↔ y ∈ t

/-- The right endpoint b has the minority port in addition to three ordinary edges. -/
def RightDegrees : Prop :=
  ∀ y, Nat.card {e // G.right e = y} + (if y = G.b then 1 else 0) = 4

/-- Close port i against the minority port and the other four at one fresh vertex. -/
noncomputable def cap (i : Fin 5) : Edge E → Option Y :=
  Sum.elim (fun e => some (G.right e)) (fun k => if k = i then some G.b else none)

variable [Fintype E]

theorem left_count (ha : Four (a G)) (s : Finset X) :
    (hit G.left s).card + (hit G.port s).card = s.card * 4 := by
  rw [← four_hits _ ha]
  simp only [hit,card_filter,Fintype.sum_sum_type]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : G.left x ∈ s <;> simp [a,h]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : G.port i ∈ s <;> simp [a,h]

theorem cap_four (hb : RightDegrees G) (i : Fin 5) : Four (cap G i) := by
  intro y
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Fintype.sum_sum_type]
  cases y with
  | none =>
    simp [cap]
    exact (by decide : ∀ j : Fin 5, (∑ x : Fin 5, if x = j then 0 else 1 : ℕ) = 4) i
  | some y =>
    have h := hb y
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] at h
    simp only [show (y = G.b) = (G.b = y) from propext eq_comm] at h
    simpa [cap, ite_and] using h

theorem right_count (hb : RightDegrees G) (t : Finset Y) (bt : G.b ∈ t) :
    (hit G.right t).card + 1 = t.card * 4 := by
  have h := four_hits _ (cap_four G hb 0) (t.image some)
  rw [card_image_of_injective _ (Option.some_injective _)] at h
  rw [← h]
  simp only [hit,card_filter,Fintype.sum_sum_type]
  simp [cap,bt]

/-- The discarded label has no slot. Ordinary edges into b cannot
belong to the matching for the repeated color. -/
def Allowed (d : Fin 5) : Edge E → Prop :=
  Sum.elim (fun e => G.right e ≠ G.b) (fun i => i ≠ d)

def slot (P : Finset (Fin 5)) : Edge E → Option Y :=
  Sum.elim (fun e => some (G.right e)) (fun i => if i ∈ P then some G.b else none)

def Adj (d : Fin 5) (P : Finset (Fin 5)) (x : X) (y : Option Y) : Prop :=
  ∃ e, Allowed G d e ∧ a G e = x ∧ slot G P e = y

variable [Fintype Y]

/-- The two special slots are b and the fresh vertex. If neither
is reached, equality in the incidence bound would disconnect the piece. -/
theorem hall (ha : Four (a G)) (hb : RightDegrees G) (hc : Connected G)
    (d : Fin 5) (P : Finset (Fin 5))
    (hp : ∃ i, i ≠ d ∧ i ∈ P) (hq : ∃ i, i ≠ d ∧ i ∉ P)
    (s : Finset X) (v : Finset (Option Y))
    (reach : ∀ x ∈ s, ∀ y, Adj G d P x y → y ∈ v) :
    s.card ≤ v.card := by
  classical
  let t := insert G.b (univ.filter fun y => some y ∈ v)
  have bt : G.b ∈ t := mem_insert_self _ _
  have incl : hit G.left s ⊆ hit G.right t := by
    intro e he
    rw [mem_hit] at *
    by_cases h : G.right e = G.b
    · exact h.symm ▸ bt
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,
        reach _ he _ ⟨.inl e,h,rfl,rfl⟩⟩)
  have l := left_count G ha s
  have r := right_count G hb t bt
  have bound := card_le_card incl
  have ports : ∀ i ∈ hit G.port s, i ≠ d → (if i ∈ P then some G.b else none) ∈ v :=
    fun i hi hd => reach _ (mem_hit.mp hi) _ ⟨.inr i,hd,rfl,rfl⟩
  have sz : t.card = (t.image some).card := (card_image_of_injective _ (Option.some_injective _)).symm
  have sub : t.image some ⊆ insert (some G.b) (v.erase none) := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rcases mem_insert.mp hy with h|h
    · exact mem_insert.mpr (.inl (congrArg some h))
    · exact mem_insert_of_mem (mem_erase.mpr ⟨by simp,(mem_filter.mp h).2⟩)
  have sz' := card_le_card sub
  have limit := card_le_univ (hit G.port s)
  rw [Fintype.card_fin] at limit
  have miss : (some G.b ∉ v ∨ none ∉ v) → (hit G.port s).card < 5 := by
    intro h
    by_contra! ge
    have full : hit G.port s = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using ge)
    obtain ⟨i,di,hi⟩ := hp
    obtain ⟨j,dj,hj⟩ := hq
    have m := ports i (by simp [full]) di
    have n := ports j (by simp [full]) dj
    simp only [ite_eq_left hi] at m
    simp only [ite_eq_right hj] at n
    exact h.elim (· m) (· n)
  by_cases hm : some G.b ∈ v
  · have hmem : some G.b ∈ v.erase none := mem_erase.mpr ⟨by simp,hm⟩
    rw [insert_eq_of_mem hmem] at sz'
    by_cases hn : none ∈ v
    · have hne := card_pos.mpr (show v.Nonempty from ⟨none,hn⟩)
      rw [card_erase_of_mem hn] at sz'
      omega
    · rw [erase_eq_of_notMem hn] at sz'
      have := miss (.inr hn)
      omega
  have short := card_insert_le (some G.b) (v.erase none)
  by_cases hn : none ∈ v
  · have hne := card_pos.mpr (show v.Nonempty from ⟨none,hn⟩)
    rw [card_erase_of_mem hn] at short
    have := miss (.inl hm)
    omega
  rw [erase_eq_of_notMem hn] at short sz'
  have only : hit G.port s ⊆ {d} := by
    intro i hi
    apply mem_singleton.mpr
    by_contra ne
    have := ports i hi ne
    split at this <;> contradiction
  have one := card_le_card only
  rw [card_singleton] at one
  by_contra! bad
  have eq := eq_of_subset_of_card_le incl (by omega)
  have inside (x : X) : x ∈ s :=
    (hc s t (by intro e; rw [← mem_hit, ← mem_hit, eq]) x G.b).mpr bt
  obtain ⟨i,di,_⟩ := hp
  exact di (mem_singleton.mp (only (mem_hit.mpr (inside _))))

/-- The one minority incidence has color h. Each other color occurs
once among the five majority positions. -/
def Feasible (i j : Fin 5) : Prop :=
  ∃ (c : Edge E → Fin 4) (h : Fin 4),
    (∀ e f, e ≠ f → a G e = a G f → c e ≠ c f) ∧
    (∀ e f, e ≠ f → G.right e = G.right f → c (.inl e) ≠ c (.inl f)) ∧
    (∀ e, G.right e = G.b → c (.inl e) ≠ h) ∧
    (∀ k, c (.inr k) = h ↔ k = i ∨ k = j) ∧
    (∀ k l, k ≠ i → l ≠ i → c (.inr k) = c (.inr l) → k = l)

variable [Fintype X]

theorem paint (ha : Four (a G)) (hb : RightDegrees G) (i j : Fin 5) (ne : i ≠ j)
    (M : Edge E → Prop) (L : Covers (a G) M) (R : Covers (cap G i) M)
    (mi : M (.inr i)) (mj : M (.inr j)) : Feasible G i j := by
  obtain ⟨c,hc,h0⟩ := extend_factor _ _ ha (cap_four G hb i) M L R
  have distinct (k l : Fin 5) (hk : k ≠ i) (hl : l ≠ i)
      (eq : c (.inr k) = c (.inr l)) : k = l := by
    by_contra n
    exact hc _ _ (fun e => n (Sum.inr.inj e)) (.inr (by simp [cap,hk,hl])) eq
  refine ⟨c,0,fun e f n h => hc e f n (.inl h),?_,?_,?_,distinct⟩
  · intro e f n h
    exact hc _ _ (fun w => n (Sum.inl.inj w)) (.inr (by simp [cap,h]))
  · intro e he eq
    exact hc (.inl e) (.inr i) (by simp) (.inr (by simp [cap,he]))
      (eq.trans (h0 _ mi).symm)
  · intro k
    constructor
    · intro eq
      exact or_iff_not_imp_left.mpr fun nk => distinct k j nk ne.symm (eq.trans (h0 _ mj).symm)
    · rintro (rfl|rfl)
      · exact h0 _ mi
      · exact h0 _ mj

/-- A matching selects one majority position in each part. Only
the selected position in P is joined to b in the quartic closure. -/
theorem crossing (ha : Four (a G)) (hb : RightDegrees G) (hc : Connected G)
    (d : Fin 5) (P : Finset (Fin 5))
    (hp : ∃ i, i ≠ d ∧ i ∈ P) (hq : ∃ i, i ≠ d ∧ i ∉ P) :
    ∃ i j, i ≠ d ∧ j ≠ d ∧ i ∈ P ∧ j ∉ P ∧ Feasible G i j := by
  classical
  obtain ⟨f,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (Adj G d P)).mp (fun s => hall G ha hb hc d P hp hq s _
      (fun x hx y hy => mem_filter.mpr ⟨mem_univ _,x,hx,hy⟩))
  have size : Fintype.card X = Fintype.card (Option Y) := by
    have h := four_hits _ ha univ
    have k := four_hits _ (cap_four G hb d) univ
    simp only [hit,mem_univ,filter_true,card_univ] at h k
    omega
  have surj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq size)).mp inj
  unfold Adj at ok
  choose pick good using ok
  obtain ⟨u,hu⟩ := surj (some G.b)
  obtain ⟨v,hv⟩ := surj none
  obtain ⟨i,ei,di,pi⟩ : ∃ i, pick u = .inr i ∧ i ≠ d ∧ i ∈ P := by
    have z := good u
    rw [hu] at z
    cases w : pick u with
    | inl e => rw [w] at z; exact (z.1 (Option.some.inj z.2.2)).elim
    | inr k =>
      rw [w] at z
      exact ⟨k,rfl,z.1,by simpa [slot] using z.2.2⟩
  obtain ⟨j,ej,dj,pj⟩ : ∃ j, pick v = .inr j ∧ j ≠ d ∧ j ∉ P := by
    have z := good v
    rw [hv] at z
    cases w : pick v with
    | inl e => rw [w] at z; simp [slot] at z
    | inr k =>
      rw [w] at z
      refine ⟨k,rfl,z.1,?_⟩
      intro yes
      simp [slot,yes] at z
  have right (x) : cap G i (pick x) = f x := by
    have z := (good x).2.2
    cases w : pick x with
    | inl e => rw [w] at z; exact z
    | inr k =>
      rw [w] at z
      by_cases pk : k ∈ P
      · have xu : x = u := inj (by simpa [slot,pk,hu] using z.symm)
        have ki := Sum.inr.inj (w.symm.trans ((congrArg pick xu).trans ei))
        simpa [slot,pk,cap,ki,pi] using z
      · have ki : k ≠ i := fun e => pk (e.symm ▸ pi)
        simpa [slot,pk,cap,ki] using z
  refine ⟨i,j,di,dj,pi,pj,paint G ha hb i j (fun e => pj (e ▸ pi))
    (Set.range pick) ?_ ?_ ⟨u,ei⟩ ⟨v,ej⟩⟩
  · intro x
    refine ⟨pick x,⟨⟨x,rfl⟩,(good x).2.1⟩,?_⟩
    rintro _ ⟨⟨y,rfl⟩,eq⟩
    exact congrArg pick ((good y).2.1.symm.trans eq)
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    refine ⟨pick x,⟨⟨x,rfl⟩,right x⟩,?_⟩
    rintro _ ⟨⟨z,rfl⟩,eq⟩
    exact congrArg pick (inj ((right z).symm.trans eq))

end TwoStars.Five
