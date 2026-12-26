/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.SlotCut

@[expose] public section

namespace TwoStars.Palette
open Finset GalvinMultigraph
open scoped Classical
abbrev Bit := Fin 2
abbrev Paint := Bit ⊕ Bit
variable {V E : Type*} [Fintype V] {a b : E → V} {s : Finset E} {U : Finset V}

def Pairing (U : Finset V) (p q : V → Bit) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, p u = p v → q u = q v → u = v

omit [Fintype V] in
theorem pair_up (h : U.card = 4) : ∃ p q, Pairing U p q := by
  let e : U ≃ Bit × Bit := Fintype.equivOfCardEq (by simp [h,Bit])
  let f := fun x => if i : x ∈ U then e ⟨x,i⟩ else (0,0)
  refine ⟨fun x => (f x).1,fun x => (f x).2,?_⟩
  intro u hu v hv p q
  have eq : f u = f v := Prod.ext p q
  simp only [f,dite_eq_left hu,dite_eq_left hv] at eq
  exact congrArg Subtype.val (e.injective eq)

noncomputable def group (U : Finset V) (p : V → Bit) (v : V) : Bit ⊕ V :=
  if v ∈ U then .inl (p v) else .inr v

omit [Fintype V] in
theorem grouped_degree {p q : V → Bit} (pq : Pairing U p q)
    (deg : ∀ v, (incident a b s v).card ≤ 2)
    (single : ∀ v ∈ U, (incident a b s v).card = 1)
    (f : E → V) (endpt : ∀ i, a i = f i ∨ b i = f i) (z : Bit ⊕ V) :
    Nat.card {e : s // group U p (f e.val) = z} ≤ 2 := by
  rw [Nat.card_eq_fintype_card]
  let T := {e : s // group U p (f e.val) = z}
  have seen (i : T) : i.val.val ∈ incident a b s (f i.val.val) :=
    mem_filter.mpr ⟨i.val.property,endpt _⟩
  cases z with
  | inr v =>
    have eq (i : T) : f i.val.val = v := by
      have e := i.property
      unfold group at e
      split at e
      · contradiction
      exact Sum.inr.inj e
    let g : T → incident a b s v := fun i => ⟨i.val.val,Eq.mp (congrArg (fun z => i.val.val ∈ incident a b s z) (eq i)) (seen i)⟩
    have inj : Function.Injective g := by
      intro i j h
      have t := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext t)
    exact (Fintype.card_le_of_injective g inj).trans (by simpa using deg v)
  | inl j =>
    have eq (i : T) : f i.val.val ∈ U ∧ p (f i.val.val) = j := by
      have e := i.property
      unfold group at e
      split at e
      · exact ⟨by assumption,Sum.inl.inj e⟩
      contradiction
    let g : T → Bit := fun i => q (f i.val.val)
    have inj : Function.Injective g := by
      intro i k e
      have same := pq _ (eq i).1 _ (eq k).1 ((eq i).2.trans (eq k).2.symm) e
      obtain ⟨u,h⟩ := card_eq_one.mp (single _ (eq i).1)
      have m := seen i
      have n := seen k
      rw [← same,h] at n
      rw [h] at m
      exact Subtype.ext (Subtype.ext ((mem_singleton.mp m).trans (mem_singleton.mp n).symm))
    exact (Fintype.card_le_of_injective g inj).trans_eq (Fintype.card_fin 2)

theorem paint_pairs {p q : V → Bit} (pq : Pairing U p q)
    (deg : ∀ v, (incident a b s v).card ≤ 2)
    (single : ∀ v ∈ U, (incident a b s v).card = 1)
    (side : (∀ i, a i ∉ U) ∨ (∀ i, b i ∉ U)) :
    ∃ (c : E → Bit) (r : V → Bit), Pairing U p r ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = a j ∨ b i = b j → c i ≠ c j) ∧
      ∀ v ∈ U, ∀ e ∈ incident a b s v, c e = r v := by
  obtain ⟨g,_,h⟩ := galvin_of_degree_bound
    (fun i : s => group U p (a i.val)) (fun i : s => group U p (b i.val)) 2
    (grouped_degree pq deg single a (fun _ => .inl rfl))
    (grouped_degree pq deg single b (fun _ => .inr rfl))
    (fun _ => (univ : Finset Bit)) (by simp [Bit])
  let c : E → Bit := fun i => if m : i ∈ s then g ⟨i,m⟩ else 0
  have choose (v : V) : ∃ t, v ∈ U → ∀ e ∈ incident a b s v, c e = t := by
    by_cases hv : v ∈ U
    · obtain ⟨e,k⟩ := card_eq_one.mp (single v hv)
      exact ⟨c e,fun _ i hi => congrArg c (mem_singleton.mp (k ▸ hi))⟩
    exact ⟨0,fun m => (hv m).elim⟩
  choose r hr using choose
  refine ⟨c,r,?_,?_,hr⟩
  · intro u hu v hv x y
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (incident a b s u).card by rw [single u hu]; decide)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (incident a b s v).card by rw [single v hv]; decide)
    have eq := (hr u hu i hi).trans (y.trans (hr v hv j hj).symm)
    obtain ⟨mi,ai⟩ := mem_filter.mp hi
    obtain ⟨mj,aj⟩ := mem_filter.mp hj
    simp only [c,dite_eq_left mi,dite_eq_left mj] at eq
    have same (e : group U p (a i) = group U p (a j) ∨ group U p (b i) = group U p (b j)) : i = j :=
      congrArg Subtype.val (Classical.byContradiction fun n => h ⟨i,mi⟩ ⟨j,mj⟩ n e eq)
    rcases side with l|l
    · have f := ai.resolve_left (fun e => l i (e.symm ▸ hu))
      have k := aj.resolve_left (fun e => l j (e.symm ▸ hv))
      exact f.symm.trans ((congrArg b (same (.inr (by simp [f,k,group,hu,hv,x])))).trans k)
    · have f := ai.resolve_right (fun e => l i (e.symm ▸ hu))
      have k := aj.resolve_right (fun e => l j (e.symm ▸ hv))
      exact f.symm.trans ((congrArg a (same (.inl (by simp [f,k,group,hu,hv,x])))).trans k)
  · intro i mi j mj n e
    simp only [c,dite_eq_left mi,dite_eq_left mj]
    exact h _ _ (fun m => n (congrArg Subtype.val m))
      (e.imp (congrArg (group U p)) (congrArg (group U p)))

end TwoStars.Palette
