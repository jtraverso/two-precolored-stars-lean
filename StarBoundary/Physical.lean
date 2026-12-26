/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Routes
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace TwoStars.Switch
open TwoStars.Paths
open scoped Classical
variable {A B E : Type*}

def chargeAt (a b : Color) (w : E → Nat) (c : E → Color) (e : E) : Move :=
  (if c e = a then w e else 0, if c e = b then w e else 0)

variable (l : E → Option A) (r : E → Option B) (c : E → Color)
    (a b : Color) (w : E → Nat)

abbrev InPort := {x // source l r c a b x = none}
abbrev OutPort := {x // target l r c a b x = none}

def incoming (d : E → Color) (x : InPort l r c a b) := chargeAt a b w d x.val.val
def outgoing (d : E → Color) (x : OutPort l r c a b) := chargeAt a b w d x.val.val

theorem charge_repaint (ne : a ≠ b) (D : Chosen c a b → Prop)
    (x : Chosen c a b) (k : Bool) (h : D x ↔ k = true) :
    chargeAt a b w (repaint c a b D) x.val =
      if k then flip (chargeAt a b w c x.val) else chargeAt a b w c x.val := by
  have e : repaint c a b D x.val =
      if D x then Equiv.swap a b (c x.val) else c x.val := by
    unfold repaint
    rw [dite_eq_left x.property]
  unfold chargeAt
  rw [e,h]
  cases k <;> rcases x.property with he|he <;> simp [flip,he,ne,Ne.symm ne]

def enumAll {T : Type*} (q : List T) := q.Nodup ∧ ∀ x, x ∈ q

theorem enum_perm {X Y : Type*} {q : List X} {s : List Y} (hq : enumAll q)
    (hs : enumAll s) (f : X ≃ Y) : (q.map f).Perm s := by
  apply (List.perm_ext_iff_of_nodup (hq.1.map f.injective) hs.1).mpr
  intro y
  exact ⟨fun _ => hs.2 y,fun _ => List.mem_map.mpr ⟨f.symm y,hq.2 _,f.apply_symm_apply y⟩⟩

variable (q : List (InPort l r c a b)) (s : List (OutPort l r c a b))

def boundarySum (d : E → Color) : Move :=
  add (total (q.map (incoming l r c a b w d))) (total (s.map (outgoing l r c a b w d)))

/-- For any chosen order of the physical inputs and outputs, find a matching
of the numerical lists. Every sublist gives a proper recoloring with the
claimed new loads. Path weights need not distinguish individual ports. -/
theorem physical_routes [Finite E] (ne : a ≠ b) (hl : Full l c) (hr : Full r c)
    (hq : enumAll q) (hs : enumAll s) :
    let xs := q.map (incoming l r c a b w c)
    let ys := s.map (outgoing l r c a b w c)
    let old := boundarySum l r c a b w q s c
    ∃ zs, List.Perm zs ys ∧ xs.length = zs.length ∧
      ∀ m : List Move, m.Sublist (List.zipWith add xs zs) →
        ∃ d, Full l d ∧ Full r d ∧
          (∀ e i, i ≠ a → i ≠ b → (d e = i ↔ c e = i)) ∧
          boundarySum l r c a b w q s d =
            (old.1 - (total m).1 + (total m).2,old.2 - (total m).2 + (total m).1) := by
  obtain ⟨f,hf⟩ := switch_paths l r c a b ne hl hr
  let u := incoming l r c a b w c
  let v := outgoing l r c a b w c ∘ f
  have perm (d) : (q.map (outgoing l r c a b w d ∘ f)).Perm
      (s.map (outgoing l r c a b w d)) := by
    rw [← List.map_map]
    exact (enum_perm hq hs f).map _
  refine ⟨q.map v,perm c,by simp,?_⟩
  intro m hm
  rw [zip_routes] at hm
  obtain ⟨pick,rfl⟩ := select_routes _ hq.1 _ _ hm
  obtain ⟨D,hx,hy,hl',hr'⟩ := hf (fun x => pick x = true)
  let d := repaint c a b D
  refine ⟨d,hl',hr',?_,?_⟩
  · intro e i ia ib
    unfold d repaint
    split
    next he =>
      split
      · rcases he with he|he <;> simp [he,Ne.symm ia,Ne.symm ib]
      · rfl
    · rfl
  · have a1 : incoming l r c a b w d = fun x => if pick x then flip (u x) else u x :=
      funext fun x => charge_repaint c a b w ne D x.val _ (hx x)
    have a2 : outgoing l r c a b w d ∘ f = fun x => if pick x then flip (v x) else v x :=
      funext fun x => charge_repaint c a b w ne D (f x).val _ (hy x)
    unfold boundarySum
    rw [← total_perm (perm d),← total_perm (perm c),a1,a2]
    exact (route_account q pick u v).2.2

end TwoStars.Switch
