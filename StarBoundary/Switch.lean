/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Std

@[expose] public section

/-!
Section 6. An original position contributes its own bit. The two cut
multisets use two bits apiece. For t ≤ 3 no carry is possible. Sorting
the four color totals forgets the names of colors, keeping zero totals.
The input semantics are stated as Closed below.
-/
namespace TwoStars.Switch
abbrev Word := List Nat
abbrev Move := Nat × Nat
abbrev Step := Word × Nat × Nat

def encode (a b c d : Nat) : Nat :=
  let l := min a b
  let h := max a b
  let r := min c d
  let s := max c d
  let x := max l r
  let y := min h s
  min l r + 1024 * (min x y + 1024 * (max x y + 1024 * max h s))

def weight (t p i : Nat) : Nat :=
  if i < 6-p then 2^i else if i < 6-p+t then 64 else 256

def bucket (t p : Nat) (w : Word) (a : Nat) : Nat :=
  w.zipIdx.foldl (fun v z => if z.1 == a then v + weight t p z.2 else v) 0

def key (t p : Nat) (w : Word) : Nat :=
  let f := bucket t p w
  encode (f 0) (f 1) (f 2) (f 3)

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [0,1,2,3].flatMap fun c => (words n).map (c :: ·)

def targets (t p : Nat) : List Word :=
  [[0,1,2,1,2,0],[0,1,2,2,0,1]].flatMap fun (z : Word) =>
    (words (t-p)).map fun m => z.drop p ++ z.take p ++ m ++ m

def lifts (t p : Nat) : List Nat :=
  ((targets t p).filter (fun w => ((w.drop (6-p)).take t).eraseDups.length == t)).map (key t p)

/-- A move records the two amounts sent from a to b and from b to a.
One endpoint list contains a on the left and b on the right.
The complementary list contains b on the left and a on the right. -/
def ends (t p : Nat) (w : Word) (a b : Nat) (side : Bool) : List Move :=
  w.zipIdx.filterMap fun z =>
    let left := decide (z.2 < 3-p) || (decide (6-p ≤ z.2) && decide (z.2 < 6-p+t))
    if z.1 == a && left == side then some (weight t p z.2,0)
    else if z.1 == b && left != side then some (0,weight t p z.2)
    else none

def add (x y : Move) : Move := (x.1+y.1,x.2+y.2)

/-- Only distinct choices of the next partner are needed. Erase exactly
one occurrence of the selected type from the full list. -/
def pairings : List Move → List Move → List (List Move)
  | [],ys => if ys.isEmpty then [[]] else []
  | x::xs,ys => ys.eraseDups.flatMap fun y =>
      (pairings xs (ys.erase y)).map (add x y :: ·)

def options : List Move → List Move
  | [] => [(0,0)]
  | m::ms => let q := options ms; q ++ q.map (add m)

def nextKey (t p : Nat) (w : Word) (a b : Nat) : Move → Nat :=
  let f := bucket t p w
  let c := [0,1,2,3].filter fun i => i != a && i != b
  let x := f a
  let y := f b
  let z := f c[0]!
  let u := f c[1]!
  fun m => encode (x - m.1 + m.2) (y - m.2 + m.1) z u

def paths (t p : Nat) (s : Step) :=
  pairings (ends t p s.1 s.2.1 s.2.2 true) (ends t p s.1 s.2.1 s.2.2 false)

def next (t p : Nat) (s : Step) := nextKey t p s.1 s.2.1 s.2.2

def valid (t p : Nat) (s : Step) : Bool :=
  s.1.length == 6-p+t+(t-p) && s.1.all (· < 4) &&
  decide (s.2.1 < 4) && decide (s.2.2 < 4) && s.2.1 != s.2.2

/-- Outstanding graph obligation: a realizable word admits one actual
pairing for which every simultaneous path switch is realizable. -/
def Closed (t p : Nat) (live : Nat → Prop) : Prop :=
  ∀ s : Step, valid t p s → live (key t p s.1) →
    ∃ q ∈ paths t p s, ∀ m ∈ options q, live (next t p s m)

def checkStep (t p : Nat) (ban : List Nat) (s : Step) : Bool :=
  valid t p s && (paths t p s).all fun q =>
    (options q).any fun m => ban.contains (next t p s m)

def enlarge (t p : Nat) (ban : List Nat) (r : List Step) :=
  r.map (fun s => key t p s.1) ++ ban

def replay (t p : Nat) (ban : List Nat) : List (List Step) → Bool
  | [] => (targets t p).all fun w => ban.contains (key t p w)
  | r::rs => r.all (checkStep t p ban) && replay t p (enlarge t p ban r) rs

theorem sound {t p : Nat} {live : Nat → Prop} (hc : Closed t p live)
    (rs : List (List Step)) (ban : List Nat) (ok : replay t p ban rs)
    (absent : ∀ x ∈ ban, ¬live x) : ∀ w ∈ targets t p, ¬live (key t p w) := by
  induction rs generalizing ban with
  | nil =>
    intro w hw
    have hit := List.all_eq_true.mp (show (targets t p).all
      (fun w => ban.contains (key t p w)) = true from ok) w hw
    exact absent _ (by simpa using hit)
  | cons r rs ih =>
    rw [replay,Bool.and_eq_true] at ok
    apply ih _ ok.2
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      have step := List.all_eq_true.mp ok.1 s hs
      rw [checkStep,Bool.and_eq_true] at step
      intro h
      obtain ⟨q,hq,hgood⟩ := hc s step.1 h
      obtain ⟨m,hm,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp step.2 q hq)
      exact absent _ (by simpa using hit : next t p s m ∈ ban) (hgood m hm)
    · exact absent _ hx

def Progress (t p : Nat) : Prop :=
  ∀ live, Closed t p live → (∃ w ∈ targets t p, live (key t p w)) →
    ∃ x ∈ lifts t p, live x

theorem progress_of_replay (t p : Nat) (rs : List (List Step))
    (ok : replay t p (lifts t p) rs) : Progress t p := by
  intro live hc
  rintro ⟨w,hw,h⟩
  apply Classical.byContradiction
  intro fail
  have h0 : ∀ x ∈ lifts t p, ¬live x := fun x hx h' => fail ⟨x,hx,h'⟩
  exact sound hc rs _ ok h0 w hw h

end TwoStars.Switch
