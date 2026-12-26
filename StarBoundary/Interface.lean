/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Mass
public import StarBoundary.Lift

@[expose] public section

namespace TwoStars.Switch
open TwoStars.Paths
variable {A B E : Type*}

def rest (a b : Nat) := [0,1,2,3].filter fun i => i != a && i != b
def packed (a b : Nat) (f : Nat → Nat) :=
  encode (f a) (f b) (f (rest a b)[0]!) (f (rest a b)[1]!)

theorem rest_other : ∀ a b : Color, a ≠ b →
    (rest a.val b.val)[0]! ≠ a.val ∧ (rest a.val b.val)[0]! ≠ b.val ∧
    (rest a.val b.val)[1]! ≠ a.val ∧ (rest a.val b.val)[1]! ≠ b.val := by
  decide +kernel

variable (l : E → Option A) (r : E → Option B) (ports : List E) (w : E → Nat)

/-- The key of a proper coloring, with any two different colors listed first. -/
def GraphKey (k : Nat) : Prop :=
  ∃ c : E → Color, Full l c ∧ Full r c ∧ ∃ a b : Color, a ≠ b ∧
    packed a.val b.val (mass w ports c) = k

/-- Static indexing of a word at the exposed incidences. This asks only for
the original coloring and the two lists before any paths are chosen. -/
def Indexed (t p : Nat) (z : Word) (i j : Nat) : Prop :=
  ∃ (c : E → Color) (a b : Color), a.val = i ∧ b.val = j ∧
    Full l c ∧ Full r c ∧ mass w ports c = bucket t p z ∧
    ∃ (q : List (InPort l r c a b)) (s : List (OutPort l r c a b)),
      enumAll q ∧ enumAll s ∧ covers ports l r c a b q s ∧
      q.map (incoming l r c a b w c) = ends t p z i j true ∧
      s.map (outgoing l r c a b w c) = ends t p z i j false

def Readable (t p : Nat) : Prop :=
  ∀ s : Step, valid t p s → GraphKey l r ports w (key t p s.1) →
    Indexed l r ports w t p s.1 s.2.1 s.2.2

theorem graph_paths [Finite E] {t p : Nat} (readable : Readable l r ports w t p) :
    PathSwitches t p (GraphKey l r ports w) := by
  rintro ⟨z,i,j⟩ ok live
  obtain ⟨c,a,b,rfl,rfl,hl,hr,old,q,s,hq,hs,cv,eq1,eq2⟩ := readable _ ok live
  have ne : a ≠ b := by
    intro e
    subst b
    simp [valid] at ok
  obtain ⟨zs,hzs,len,swap⟩ := physical_routes l r c a b w q s ne hl hr hq hs
  change ∃ zs, List.Perm zs (ends t p z a.val b.val false) ∧
    (ends t p z a.val b.val true).length = zs.length ∧
    ∀ m : List Move, m.Sublist (List.zipWith add (ends t p z a.val b.val true) zs) →
      GraphKey l r ports w (nextKey t p z a.val b.val (total m))
  rw [← eq1,← eq2]
  refine ⟨zs,hzs,len,?_⟩
  intro m hm
  obtain ⟨d,dl,dr,other,cost⟩ := swap m hm
  refine ⟨d,dl,dr,a,b,ne,?_⟩
  have before := projected w ports l r c a b q s cv c (by intros; rfl)
  have after := projected w ports l r c a b q s cv d other
  rw [after,before,old] at cost
  obtain ⟨i0,j0,i1,j1⟩ := rest_other a b ne
  unfold packed
  rw [other_mass w ports other _ i0 j0,other_mass w ports other _ i1 j1,
      (Prod.mk.inj cost).1,(Prod.mk.inj cost).2,old]
  rfl

theorem graph_lift [Finite E] {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1)
    (readable : Readable l r ports w t p)
    (initial : ∃ z ∈ targets t p, GraphKey l r ports w (key t p z)) :
    ∃ z ∈ targets t p, GraphKey l r ports w (key t p z) ∧ Restores t p z :=
  restored_target ht hp (graph_paths l r ports w readable) initial

end TwoStars.Switch
