/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Frame

@[expose] public section

namespace TwoStars.Pole.Choice
open Finset TwoStars.Switch TwoStars.Switch.Marking
open scoped Classical
noncomputable section
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)

def locate (e : E) : s.G :=
  if a : K.left e = s.x then
    if b : K.right e = s.y then
      .inr (.inr (s.pairIndex.symm ⟨e,by simp [bundle,a,b]⟩))
    else .inl (newR (s.rightIndex.symm ⟨e,by simp [a,b]⟩))
  else if b : K.right e = s.y then
    .inl (newL (s.leftIndex.symm ⟨e,by simp [a,b]⟩))
  else .inl (.inl ⟨e,a,b⟩)

theorem code_locate (e : E) : s.code (s.locate e) = .inl e := by
  unfold locate
  split <;> split <;> simp only [newL,newR,code,Equiv.apply_symm_apply]

theorem code_ne (g : s.G) : s.code g ≠ lStar none := by
  rcases g with ((e|((i|i)|(i|i)))|(i|i)) <;> simp [code,lStar]

theorem recover_ordinary (g : s.G) (e : E) (eq : s.code g = .inl e) :
    s.locate e = g := by
  rcases g with ((d|((i|i)|(i|i)))|(i|i)) <;> simp [code] at eq <;> subst e
  · simp [locate,d.property.1,d.property.2]
  · obtain ⟨r,l⟩ := s.left_spec i
    simp [locate,l,r,newL]
  · obtain ⟨l,r⟩ := s.right_spec i
    simp [locate,l,r,newR]
  · obtain ⟨l,r⟩ := s.pair_spec i
    simp [locate,l,r] <;> exact s.pairIndex.symm_apply_apply i

theorem code_left (i : I) : ∃! g : s.G, s.code g = lStar (some i) := by
  obtain ⟨j,rfl⟩ := s.σ.surjective i
  by_cases h : j.val < s.p
  · let a : Fin s.p := ⟨j.val,h⟩
    refine ⟨.inr (.inl a),rfl,?_⟩
    rintro ((e|((u|v)|(x|y)))|(b|z)) eq <;> simp [code,lStar] at eq
    · have := congrArg Fin.val eq
      simp only [after] at this
      omega
    · have := congrArg Fin.val eq
      exact congrArg (fun q : Fin s.p => Sum.inr (Sum.inl q)) (Fin.ext this)
  · let a : Fin (3-s.p) := ⟨j.val-s.p,by have : j.val < 3 := j.isLt; omega⟩
    have aj : s.after a = j := Fin.ext (Nat.sub_add_cancel (by omega))
    refine ⟨.inl (oldL a),by simp [oldL,code,aj,lStar],?_⟩
    rintro ((e|((u|v)|(x|y)))|(b|z)) eq <;> simp [code,lStar] at eq
    · have := congrArg Fin.val (eq.trans aj.symm)
      simp only [after] at this
      have e : u = a := Fin.ext (Nat.add_right_cancel this)
      rw [e]; rfl
    · have := congrArg Fin.val eq
      simp only [before] at this
      omega

theorem code_right (i : I) : ∃! g : s.G, s.code g = rStar (some i) := by
  obtain ⟨j,rfl⟩ := s.τ.surjective i
  refine ⟨.inl (oldR j),rfl,?_⟩
  rintro ((e|((u|v)|(x|y)))|(b|z)) eq <;> simp [code,rStar] at eq
  rw [eq]; rfl

theorem code_exact {e : Edges E} (h : e ≠ lStar none) : ∃! g : s.G, s.code g = e := by
  rcases e with e|((_|i)|j)
  · exact ⟨s.locate e,s.code_locate e,fun g eq => (s.recover_ordinary g e eq).symm⟩
  · exact (h rfl).elim
  · exact s.code_left i
  · exact s.code_right j

end
end TwoStars.Pole.Choice
