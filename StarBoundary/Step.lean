/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Return
public import StarBoundary.Six

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph TwoStars.Switch TwoStars.Switch.Marking TwoStars.Paths
open scoped Classical
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order}

namespace Choice
variable (s : K.Choice o)

theorem pullback (c : s.G → Color) (ha : Full (s.marking.putX s.chart.left) c)
    (hb : Full (s.marking.putY s.chart.right) c) (cy : cyclic (labels c s.marking.originals)) :
    Proper K.a K.b (s.extend c) ∧
    ∀ i, s.extend c (lStar (some i)) ≠ s.extend c (rStar (some (act o i))) := by
  obtain ⟨il,ir,avoid⟩ := s.star_data c cy
  have left (e : Edges E) (he : K.a e = none) : ∃ i : Option I, e = rStar (i.map s.τ) := by
    rcases e with e|((_|k)|j) <;> simp [a] at he
    · exact ⟨none,rfl⟩
    · exact ⟨some (s.τ.symm j),by simp [rStar]⟩
  have right (e : Edges E) (he : K.b e = none) : ∃ i : Option I, e = lStar (i.map s.σ) := by
    rcases e with e|((_|k)|j) <;> simp [b] at he
    · exact ⟨none,rfl⟩
    · exact ⟨some (s.σ.symm k),by simp [lStar]⟩
  constructor
  · intro e f ne adj eq
    apply ne
    rcases adj with he|he
    · cases hx : K.a f with
      | none =>
        obtain ⟨i,rfl⟩ := left e (he.trans hx)
        obtain ⟨j,rfl⟩ := left f hx
        have : i = j := ir eq
        rw [this]
      | some x =>
        obtain ⟨g,rfl,_⟩ := s.code_exact (e := e) (fun h => by rw [h,hx] at he; cases he)
        obtain ⟨k,rfl,_⟩ := s.code_exact (e := f) (fun h => by rw [h] at hx; simp [lStar,a] at hx)
        rw [s.extend_code,s.extend_code] at eq
        apply congrArg s.code
        exact (ha (trim s.x x) (c k)).unique
          ⟨by rw [(s.endpoints g).1,he,hx]; rfl,eq⟩ ⟨by rw [(s.endpoints k).1,hx]; rfl,rfl⟩
    · cases hy : K.b f with
      | none =>
        obtain ⟨i,rfl⟩ := right e (he.trans hy)
        obtain ⟨j,rfl⟩ := right f hy
        have : i = j := il eq
        rw [this]
      | some y =>
        obtain ⟨g,rfl,_⟩ := s.code_exact (e := e) (fun h => by rw [h,hy] at he; cases he)
        obtain ⟨k,rfl,_⟩ := s.code_exact (e := f) (fun h => by rw [h] at hy; simp [lStar,b] at hy)
        rw [s.extend_code,s.extend_code] at eq
        apply congrArg s.code
        exact (hb (trim s.y y) (c k)).unique
          ⟨by rw [(s.endpoints g).2,he,hy]; rfl,eq⟩ ⟨by rw [(s.endpoints k).2,hy]; rfl,rfl⟩
  · intro i
    obtain ⟨j,rfl⟩ := s.σ.surjective i
    rw [← s.paired]
    exact avoid j

def Smaller : Prop :=
  ∀ f, s.marking.Pairing f → connected s.chart.left (s.chart.right ∘ f) →
    ∃ c, Full s.chart.left c ∧ Full (s.chart.right ∘ f) c ∧
      cyclic (labels c s.marking.smallOriginals)

theorem step [Fintype A] [Fintype B] (h : K.Cut3) (ih : s.Smaller) :
    ∃ c : Edges E → Color, Proper K.a K.b c ∧ ∀ i, c (lStar (some i)) ≠ c (rStar (some (act o i))) := by
  classical
  obtain ⟨g,hl,hr,ok⟩ := s.layout.strong_step s.ht s.hp (s.strong h) ih
  exact ⟨s.extend g,s.pullback g hl hr ok⟩
end Choice

theorem marked_step [Fintype A] [Fintype B] (K : Pole A B E)
    (ha : Four K.a) (hb : Four K.b) (h : K.Cut3)
    (smaller : ∀ o (s : K.Choice o), s.Smaller) : K.PairAvoidance := by
  have sz := K.side_sizes ha hb
  have lo := Fintype.card_le_of_injective K.l (K.distinct_ports ha hb h).1
  simp only [I,Fintype.card_fin] at lo
  rcases lt_or_ge 6 (Fintype.card A + Fintype.card B) with n|n
  · intro o
    obtain ⟨s⟩ := K.select ha hb h n o
    exact s.step h (smaller o s)
  · exact K.six_avoidance ha hb h (by omega)
end TwoStars.Pole
