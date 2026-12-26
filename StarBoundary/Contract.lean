/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Fibers
public import StarBoundary.Projection
public import StarBoundary.MixedOrders

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph TwoStars.Switch TwoStars.Switch.Marking TwoStars.Paths
open scoped Classical
universe u v w

def Bound (n : Nat) : Prop :=
  ∀ {A : Type u} {B : Type v} {E : Type w} [Fintype A] [Fintype B] [Fintype E]
    (K : Pole A B E), Fintype.card A + Fintype.card B < n →
    Four K.a → Four K.b → K.Connected → K.PairAvoidance

variable {A : Type u} {B : Type v} {E : Type w} [Fintype E]
namespace Choice
variable {K : Pole A B E} {o : Order} (s : K.Choice o)

theorem small_degrees (ha : Four K.a) (hb : Four K.b) :
    Four s.small.a ∧ Four s.small.b := by
  obtain ⟨f,q⟩ := s.layout.pairing
  constructor
  · rintro (_|x)
    · exact s.small.centers.1
    · symm
      refine (s.left_four ha x).symm.trans ?_
      apply fiber_card _ _ s.project
      · intro i; rw [s.project_a]
      · intro e he
        exact s.project_exact (by rintro rfl; cases he)
  · rintro (_|x)
    · exact s.small.centers.2
    · symm
      refine (s.right_four hb x).symm.trans ?_
      apply fiber_card _ _ (s.project ∘ f)
      · intro i; simp only [Function.comp_apply,s.project_b q,q.inv i]
      · intro e he
        obtain ⟨i,h,un⟩ := s.project_exact (e := e) (by rintro rfl; cases he)
        exact ⟨f i,by simp only [Function.comp_apply,q.inv i,h],fun j eq =>
          (q.inv j).symm.trans (congrArg f (un _ eq))⟩

theorem virtual_coloring (ha : Four K.a) (hb : Four K.b)
    (h : s.small.Connected → s.small.PairAvoidance) : s.Smaller := by
  intro f q hc
  obtain ⟨a,b⟩ := s.small_degrees ha hb
  obtain ⟨c,proper,cy⟩ := s.small.normalized (h (s.small_connected q hc))
  refine ⟨c ∘ s.project,?_,?_,?_⟩
  · exact full_pull _ _ _ _ a
      (fun i j h1 h2 => Classical.byContradiction fun ne => proper i j ne (.inl h1) h2)
      s.project_a (fun e h1 => s.project_exact (by rintro rfl; exact h1 rfl))
  · exact full_pull _ _ _ _ b
      (fun i j h1 h2 => Classical.byContradiction fun ne => proper i j ne (.inr h1) h2)
      (s.project_b q) (fun e h1 => s.project_exact (by rintro rfl; exact h1 rfl))
  · rw [← s.small_list] at cy
    simpa only [labels,List.map_map,Function.comp_def] using cy

variable [Fintype A] [Fintype B]

theorem smaller_order :
    Fintype.card s.L + Fintype.card s.R + 2 = Fintype.card A + Fintype.card B := by
  unfold L R
  have a := omit_one s.x
  have b := omit_one s.y
  omega

theorem from_bound (ha : Four K.a) (hb : Four K.b)
    (ih : Bound.{u,v,w} (Fintype.card A + Fintype.card B)) : s.Smaller := by
  obtain ⟨a,b⟩ := s.small_degrees ha hb
  apply s.virtual_coloring ha hb
  apply ih s.small _ a b
  have := s.smaller_order
  omega
end Choice

variable [Fintype A] [Fintype B]

theorem cut3_induction (K : Pole A B E) (ha : Four K.a) (hb : Four K.b)
    (h : K.Cut3) (ih : Bound.{u,v,w} (Fintype.card A + Fintype.card B)) : K.PairAvoidance :=
  K.marked_step ha hb h (fun _ s => s.from_bound ha hb ih)

end TwoStars.Pole
