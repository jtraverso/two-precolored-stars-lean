/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Choice
public import StarBoundary.Slots

@[expose] public section

namespace TwoStars.Pole.Choice
open Finset TwoStars.Switch TwoStars.Switch.Marking
open scoped Classical
noncomputable section
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)

abbrev L := {x : A // x ≠ s.x}
abbrev R := {y : B // y ≠ s.y}
abbrev D := {e : E // K.left e ≠ s.x ∧ K.right e ≠ s.y}

def leftIndex : Fin s.t ≃ ↥(hit K.right {s.y} \ hit K.left {s.x}) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,s.lc])
def rightIndex : Fin (s.t-s.p) ≃ ↥(hit K.left {s.x} \ hit K.right {s.y}) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,s.rc])
def pairIndex : Fin (4-s.t) ≃ ↥(K.bundle s.x s.y) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,s.xy])

theorem hp1 : s.p ≤ 1 := by have := s.hp; omega

def after (i : Fin (3-s.p)) : I := ⟨i.val+s.p,by omega⟩
def before (i : Fin s.p) : I := ⟨i.val,by have := s.hp1; omega⟩

theorem left_spec (i : Fin s.t) :
    K.right (s.leftIndex i).val = s.y ∧ K.left (s.leftIndex i).val ≠ s.x := by
  simpa only [mem_sdiff,mem_hit,mem_singleton] using (s.leftIndex i).property

theorem right_spec (i : Fin (s.t-s.p)) :
    K.left (s.rightIndex i).val = s.x ∧ K.right (s.rightIndex i).val ≠ s.y := by
  simpa only [mem_sdiff,mem_hit,mem_singleton] using (s.rightIndex i).property

theorem pair_spec (i : Fin (4-s.t)) :
    K.left (s.pairIndex i).val = s.x ∧ K.right (s.pairIndex i).val = s.y := by
  simpa only [bundle,mem_inter,mem_hit,mem_singleton] using (s.pairIndex i).property

def chart : Ends s.L s.R s.D s.t s.p where
  a e := ⟨K.left e.val,e.property.1⟩
  b e := ⟨K.right e.val,e.property.2⟩
  u i := ⟨K.l (s.σ (s.after i)),fun h => by
    have := (s.moved _).mp h
    unfold after at this
    simp at this⟩
  v i := ⟨K.r (s.τ i),s.bare i⟩
  s i := ⟨K.left (s.leftIndex i).val,(s.left_spec i).2⟩
  z i := ⟨K.right (s.rightIndex i).val,(s.right_spec i).2⟩

abbrev marking := slots s.D s.t s.p s.hp1
abbrev G := OpenEdge s.D s.t s.p ⊕ Extra s.t s.p
theorem layout : s.marking.Layout s.chart.left s.chart.right slotWeight :=
  s.chart.layout s.hp1

/-- Original identifiers, including separate copies of a multiple edge. -/
def code : s.G → Edges E
  | .inl (.inl e) => .inl e.val
  | .inl (.inr (.inl (.inl i))) => .inr (.inl (some (s.σ (s.after i))))
  | .inl (.inr (.inl (.inr i))) => .inr (.inr (s.τ i))
  | .inl (.inr (.inr (.inl i))) => .inl (s.leftIndex i).val
  | .inl (.inr (.inr (.inr i))) => .inl (s.rightIndex i).val
  | .inr (.inl i) => .inr (.inl (some (s.σ (s.before i))))
  | .inr (.inr i) => .inl (s.pairIndex i).val

def back {X : Type*} (x : X) : Option {z : X // z ≠ x} → X
  | none => x
  | some z => z.val

theorem incidences (g : s.G) :
    (s.marking.putX s.chart.left g).map (back s.x) = K.a (s.code g) ∧
    (s.marking.putY s.chart.right g).map (back s.y) = K.b (s.code g) := by
  rcases g with ((e|((i|i)|(i|i)))|(i|i))
  · simp [putX,putY,Marking.attach,slots,newL,newR,chart,Ends.left,Ends.right,code,a,b,back]
  · simp [putX,putY,Marking.attach,slots,newL,newR,chart,Ends.left,Ends.right,code,a,b,back]
  · simp [putX,putY,Marking.attach,slots,newL,newR,chart,Ends.left,Ends.right,code,a,b,back]
  · simp [putX,putY,Marking.attach,slots,newL,newR,chart,Ends.left,code,a,b,back,(s.left_spec i).1]
  · simp [putX,putY,Marking.attach,slots,newL,newR,chart,Ends.right,code,a,b,back,(s.right_spec i).1]
  · have h := (s.moved (s.before i)).mpr i.isLt
    simp [putX,putY,Marking.attach,code,a,b,back,h]
  · simp [putX,putY,Marking.attach,code,a,b,back,(s.pair_spec i).1,(s.pair_spec i).2]

end
end TwoStars.Pole.Choice
