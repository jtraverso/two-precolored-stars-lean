/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Switch

@[expose] public section

namespace TwoStars.Switch
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

def rounds21 : List (List Step) := [
  [
    ([0,1,0,1,2,2,2,2],2,3),
    ([0,1,1,2,0,2,2,2],2,3)]]

theorem replay21 : replay 2 1 (lifts 2 1) rounds21 = true := by
  decide +kernel

theorem progress21 : Progress 2 1 :=
  progress_of_replay _ _ _ replay21
end TwoStars.Switch
