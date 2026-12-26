/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Switch
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace TwoStars.Switch

theorem sorted_four (a b c d : Nat) :
    [a,b,c,d].Perm
      [min (min a b) (min c d),
       min (max (min a b) (min c d)) (min (max a b) (max c d)),
       max (max (min a b) (min c d)) (min (max a b) (max c d)),
       max (max a b) (max c d)] := by
  have pair (i j : Nat) : [i,j].Perm [min i j,max i j] := by
    rcases Nat.le_total i j with h|h
    · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    · rw [Nat.min_eq_right h,Nat.max_eq_left h]
      exact List.Perm.swap _ _ _
  have middle (i j k l : Nat) : [i,j,k,l].Perm [i,k,j,l] :=
    List.Perm.cons _ (List.Perm.swap _ _ _)
  exact ((pair a b).append (pair c d)).trans ((middle _ _ _ _).trans
    (((pair _ _).append (pair _ _)).trans
      (((pair _ _).append_right [_]).cons _)))

set_option maxHeartbeats 1000000 in
theorem encode_perm {a b c d e f g h : Nat}
    (u : ∀ i ∈ [a,b,c,d], i < 1024) (v : ∀ i ∈ [e,f,g,h], i < 1024)
    (eq : encode a b c d = encode e f g h) : [a,b,c,d].Perm [e,f,g,h] := by
  apply (sorted_four a b c d).trans
  apply List.Perm.symm
  apply (sorted_four e f g h).trans
  have pack {i j k l m n o q : Nat}
      (hi : i < 1024) (hj : j < 1024) (hk : k < 1024)
      (hm : m < 1024) (hn : n < 1024) (ho : o < 1024)
      (he : i + 1024 * (j + 1024 * (k + 1024*l)) = m + 1024 * (n + 1024 * (o + 1024*q))) :
      [m,n,o,q].Perm [i,j,k,l] := by
    have x : m = i := by omega
    have y : n = j := by omega
    have z : o = k := by omega
    have w : q = l := by omega
    rw [x,y,z,w]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at u v
  exact pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eq

end TwoStars.Switch
