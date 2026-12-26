/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Contract

@[expose] public section

namespace TwoStars
open Finset GalvinMultigraph Pole
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

/-- A cut respecting the old edges cannot separate the ends of e. -/
def Linked (a : E → A) (b : E → B) (e f : E) : Prop :=
  ∀ (s : Finset A) (t : Finset B), (∀ i, i ≠ e → i ≠ f → (a i ∈ s ↔ b i ∈ t)) →
    (a e ∈ s ↔ b e ∈ t)

omit [Fintype A] [Fintype B] in
theorem hall_link (a : E → A) (b : E → B) (ha : Four a) (hb : Four b) (e f : E)
    (path : Linked a b e f)
    (s : Finset A) (t : Finset B) (out : a e ∉ s) (back : b e ∈ t) (sz : t.card ≤ s.card)
    (close : ∀ i, i ≠ f → a i ∈ s → b i ∈ t) : False := by
  have L := four_hits a ha s
  have R := four_hits b hb t
  have h := card_sdiff_add_card (hit a s) (hit b t)
  have g := card_sdiff_add_card (hit b t) (hit a s)
  rw [union_comm] at g
  have sub : hit a s \ hit b t ⊆ {f} := by
    intro i hi
    obtain ⟨x,y⟩ := mem_sdiff.mp hi
    exact mem_singleton.mpr (Classical.byContradiction fun n =>
      y (mem_hit.mpr (close i n (mem_hit.mp x))))
  have bound := card_le_card sub
  rw [card_singleton] at bound
  have mem : e ∈ hit b t \ hit a s := by simp [back,out]
  have small : hit b t \ hit a s ⊆ {e} :=
    subset_of_eq (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem)
      (by rw [card_singleton]; omega)).symm
  apply out
  apply (path s t ?_).mpr back
  intro i ne nf
  refine ⟨close i nf,fun w => ?_⟩
  by_contra z
  exact ne (mem_singleton.mp (small (by simp [w,z])))

theorem link_factor (a : E → A) (b : E → B) (ha : Four a) (hb : Four b) (e f : E)
    (ne : e ≠ f) (path : Linked a b e f) :
    ∃ M : E → Prop, Covers a M ∧ Covers b M ∧ M e ∧ ¬ M f := by
  let R := fun x y => (x = a e ∧ y = b e) ∨
        (x ≠ a e ∧ ∃ i, i ≠ f ∧ a i = x ∧ b i = y)
  have hall : ∀ u : Finset A, u.card ≤ (univ.filter (fun y => ∃ x ∈ u, R x y)).card := by
    intro u
    let v := univ.filter (fun y => ∃ x ∈ u, R x y)
    by_contra! h
    change v.card < u.card at h
    apply hall_link a b ha hb e f path (u.erase (a e)) (insert (b e) v)
      (notMem_erase _ _) (mem_insert_self _ _) _ _
    · by_cases hm : a e ∈ u
      · have hv : b e ∈ v := mem_filter.mpr ⟨mem_univ _,a e,hm,.inl ⟨rfl,rfl⟩⟩
        rw [insert_eq_of_mem hv,card_erase_of_mem hm]
        omega
      · rw [erase_eq_of_notMem hm]
        exact (card_insert_le _ _).trans h
    · intro i nf hi
      obtain ⟨n,m⟩ := mem_erase.mp hi
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,a i,m,.inr ⟨n,i,nf,rfl,rfl⟩⟩)
  obtain ⟨g,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have size : Fintype.card A = Fintype.card B := by
    have l := four_hits a ha univ
    have r := four_hits b hb univ
    simp [hit] at l r
    omega
  have surj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq size)).mp inj
  have pick (x) : ∃ i, a i = x ∧ b i = g x ∧ i ≠ f ∧ (x = a e → i = e) := by
    rcases ok x with ⟨h,q⟩|⟨m,i,n,l,r⟩
    · exact ⟨e,h.symm,q.symm,ne,fun _ => rfl⟩
    · exact ⟨i,l,r,n,fun z => (m z).elim⟩
  choose j hj using pick
  refine ⟨Set.range j,?_,?_,⟨_,(hj _).2.2.2 rfl⟩,?_⟩
  · intro x
    refine ⟨j x,⟨⟨_,rfl⟩,(hj x).1⟩,?_⟩
    rintro _ ⟨⟨y,rfl⟩,eq⟩
    exact congrArg j ((hj y).1.symm.trans eq)
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    refine ⟨j x,⟨⟨_,rfl⟩,(hj x).2.1⟩,?_⟩
    rintro _ ⟨⟨z,rfl⟩,eq⟩
    exact congrArg j (inj ((hj z).2.1.symm.trans eq))
  · rintro ⟨x,h⟩
    exact (hj x).2.2.1 h

theorem separate (a : E → A) (b : E → B) (ha : Four a) (hb : Four b) (e f : E)
    (ne : e ≠ f) (path : Linked a b e f) : ∃ c : E → Fin 4, Proper a b c ∧ c e ≠ c f := by
  obtain ⟨M,L,R,y,n⟩ := link_factor a b ha hb e f ne path
  obtain ⟨c,hc,zero⟩ := extend_factor a b ha hb M L R
  refine ⟨c,hc,fun eq => ?_⟩
  obtain ⟨j,⟨m,h⟩,_⟩ := L (a f)
  exact hc j f (fun z => n (z ▸ m)) (.inl h) ((zero _ m).trans ((zero _ y).symm.trans eq))
end TwoStars
