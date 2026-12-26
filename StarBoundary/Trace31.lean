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

def rounds31 : List (List Step) := [
  [
    ([0,1,0,1,2,0,0,2,0,0],0,3),
    ([0,1,0,1,2,0,2,2,0,2],2,3),
    ([0,1,0,1,2,1,1,2,1,1],1,3),
    ([0,1,0,1,2,1,2,2,1,2],2,3),
    ([0,1,0,1,2,2,3,3,3,3],0,3),
    ([0,1,1,2,0,0,0,2,0,0],0,3),
    ([0,1,1,2,0,0,2,2,0,2],2,3),
    ([0,1,1,2,0,1,1,2,1,1],1,3),
    ([0,1,1,2,0,1,2,2,1,2],2,3),
    ([0,1,1,2,0,2,3,3,3,3],0,3)],
  [
    ([0,1,0,1,2,2,2,2,2,2],0,2),
    ([0,1,1,2,0,2,2,2,2,2],0,2)],
  [
    ([0,1,0,2,3,0,2,3,0,1],1,2),
    ([0,1,1,2,3,1,2,3,0,1],0,3),
    ([0,1,2,1,3,1,2,3,0,1],0,2),
    ([0,1,2,3,0,0,2,3,0,1],1,2)],
  [
    ([0,1,0,2,3,2,3,3,1,3],0,3),
    ([0,1,1,2,3,2,2,3,0,2],1,2)],
  [
    ([0,1,0,1,2,2,2,3,2,3],1,3),
    ([0,1,1,2,0,2,2,3,2,3],0,3)]]

theorem replay31 : replay 3 1 (lifts 3 1) rounds31 = true := by
  decide +kernel

theorem progress31 : Progress 3 1 :=
  progress_of_replay _ _ _ replay31
end TwoStars.Switch
