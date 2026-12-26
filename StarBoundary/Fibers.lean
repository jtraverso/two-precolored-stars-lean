/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Step

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph TwoStars.Switch TwoStars.Switch.Marking TwoStars.Paths
open scoped Classical
variable {A B E D X : Type*}

theorem fiber_card (u : D → Prop) (v : E → Prop) (g : D → E)
    (h : ∀ i, u i ↔ v (g i)) (ex : ∀ e, v e → ∃! i, g i = e) :
    Nat.card {i // u i} = Nat.card {e // v e} := by
  let f : {i // u i} → {e // v e} := fun i => ⟨g i.val,(h i.val).mp i.property⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro i j eq
    exact Subtype.ext ((ex _ (f j).property).unique (congrArg Subtype.val eq) rfl)
  · intro e
    obtain ⟨i,hi,_⟩ := ex _ e.property
    exact ⟨⟨i,(h i).mpr (hi.symm ▸ e.property)⟩,Subtype.ext hi⟩

theorem full_pull [Finite E] (l : D → Option X) (a : E → Option X)
    (g : D → E) (c : E → Color) (ha : Four a)
    (proper : ∀ i j, a i = a j → c i = c j → i = j)
    (ends : ∀ i, a (g i) = l i)
    (ex : ∀ e, a e ≠ none → ∃! i, g i = e) : Full l (c ∘ g) := by
  intro x t
  let f : {e // a e = some x} → Color := fun e => c e.val
  have inj : Function.Injective f := fun i j eq =>
    Subtype.ext (proper _ _ (i.property.trans j.property.symm) eq)
  let _ := Fintype.ofFinite {e // a e = some x}
  have card : Fintype.card {e // a e = some x} = Fintype.card Color := by
    simpa [Nat.card_eq_fintype_card,Color] using ha (some x)
  obtain ⟨e,he⟩ := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq card)).mp inj t
  have un := ex e.val (by rw [e.property]; simp)
  obtain ⟨i,hi⟩ := un.exists
  refine ⟨i,⟨by rw [← ends, hi,e.property],by change c (g i) = t; rw [hi]; exact he⟩,?_⟩
  rintro j ⟨hj,ct⟩
  exact un.unique (proper _ _ (by rw [ends,hj,e.property]) (ct.trans he.symm)) hi

def normal : Option I ≃ Color where
  toFun
    | none => 3
    | some i => i.castSucc
  invFun i := if h : i.val < 3 then some ⟨i.val,h⟩ else none
  left_inv := by decide
  right_inv := by decide

theorem normalized (K : Pole A B E) (h : K.PairAvoidance) :
    ∃ c, Proper K.a K.b c ∧ cyclic (labels c
      [lStar (some 0),lStar (some 1),lStar (some 2),rStar (some 0),rStar (some 1),rStar (some 2)]) := by
  obtain ⟨p,hp,d⟩ := K.to_avoid h (false,0)
  obtain ⟨c,ok,L,R⟩ := K.prescribe p hp normal
  refine ⟨c,ok,?_⟩
  have alt : ∀ q : Order, (∀ i, act q i ≠ act (false,0) i) →
      q = (false,1) ∨ q = (false,2) := by decide +kernel
  rcases alt p (fun i => (d i).symm) with rfl|rfl
  · right
    simp only [labels,List.map_cons,List.map_nil]
    rw [L,L,L,show c (rStar (some 0)) = normal (some 2) from R 2,
      show c (rStar (some 1)) = normal (some 0) from R 0,
      show c (rStar (some 2)) = normal (some 1) from R 1]
    rfl
  · left
    simp only [labels,List.map_cons,List.map_nil]
    rw [L,L,L,show c (rStar (some 0)) = normal (some 1) from R 1,
      show c (rStar (some 1)) = normal (some 2) from R 2,
      show c (rStar (some 2)) = normal (some 0) from R 0]
    rfl

theorem centers [Fintype E] (K : Pole A B E) :
    Nat.card {e // K.a e = none} = 4 ∧ Nat.card {e // K.b e = none} = 4 := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_sum_type,Fintype.sum_option]
  simp [a,b,I]

theorem omit_one [Fintype X] (x : X) :
    Fintype.card {v : X // v ≠ x} + 1 = Fintype.card X := by
  have h := Fintype.card_subtype_compl (fun v => v = x)
  have h' := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  simp only [Fintype.card_subtype_eq] at h
  change Fintype.card {v : X // v ≠ x} = _ at h
  omega

namespace Choice
variable [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)

theorem trim_iff {x : X} (u : {v : X // v ≠ x}) (e : Option X) :
    e.map (trim x) = some (some u) ↔ e = some u.val := by
  cases e with
  | none => simp
  | some v =>
    by_cases h : v = x
    · subst v; simp [trim,Ne.symm u.property]
    · simp [trim,h,Subtype.ext_iff]

theorem degree_open (l : D → Option X) (cut : List D) (add : A → Prop)
    (miss : ∀ e ∈ cut, l e = none) (u : X) :
    Nat.card {e // l e = some u} =
    Nat.card {g // Marking.attach l cut add g = some (some u)} := by
  apply fiber_card _ _ Sum.inl
  · intro e
    by_cases h : e ∈ cut <;> simp [Marking.attach,h,show e ∈ cut → l e = none from miss e]
  · rintro (e|z) h
    · exact ⟨e,rfl,fun _ eq => Sum.inl.inj eq⟩
    · by_cases ha : add z <;> simp [Marking.attach,ha] at h

theorem left_four (ha : Four K.a) (u : s.L) :
    Nat.card {i // s.chart.left i = some u} = 4 := by
  rw [degree_open _ s.marking.right (fun _ : Extra s.t s.p => True)
      (fun i hi => (s.layout.right i hi).2.2),← ha (some u.val)]
  apply fiber_card _ _ s.code
  · intro g
    change s.marking.putX s.chart.left g = _ ↔ _
    rw [(s.endpoints g).1,trim_iff]
  · intro e he
    apply s.code_exact
    rintro rfl
    cases he

theorem right_four (hb : Four K.b) (u : s.R) :
    Nat.card {i // s.chart.right i = some u} = 4 := by
  rw [degree_open _ s.marking.left (fun z : Extra s.t s.p => z.isRight = true)
      (fun i hi => (s.layout.left i hi).2.1)]
  refine Eq.trans ?_ (hb (some u.val))
  apply fiber_card _ _ s.code
  · intro g
    change s.marking.putY s.chart.right g = _ ↔ _
    rw [(s.endpoints g).2,trim_iff]
  · intro e he
    apply s.code_exact
    rintro rfl
    cases he

end Choice
end TwoStars.Pole
