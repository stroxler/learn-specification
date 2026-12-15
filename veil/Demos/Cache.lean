module

public import Veil

/-!
A coherent cache is not a lock registry. Two workers asking for the same
key can both miss before either publishes its newly created lock. Each
worker calls once; the worker's identity also names the fresh lock it creates.

Python sketches: `quint/cache/CacheBroken.qnt` and `quint/cache/CacheFixed.qnt`.
-/

veil module Cache

param installOrReuse : Bool

enum Worker = {first, second}

individual cached : Option Worker
relation started : Worker → Bool
relation pending : Worker → Bool
relation returned : Worker → Bool

#gen_state

after_init {
  cached := none
  started N := false
  pending N := false
  returned N := false
}

-- A miss and its publication are separate actions; another worker can run between them.
action lookup (worker : Worker) {
  require ¬ started worker
  let previous := cached
  started worker := true
  if hit : previous.isSome then
    -- Lean's Option.get takes the evidence from the branch; no unchecked unwrap.
    returned (previous.get hit) := true
  else
    pending worker := true
}

action finishMiss (worker : Worker) {
  require pending worker
  pending worker := false
  -- The repaired registry atomically installs the candidate or returns the winner.
  let lock := if installOrReuse then cached.getD worker else worker
  cached := some lock
  returned lock := true
}

safety [oneLock] returned A ∧ returned B → A = B

#gen_spec

-- Expected counterexamples are information in this tutorial, not build failures.
set_option veil.violationIsError false in
#simulate interpreted { installOrReuse := false } {} (numTraces := 32) (maxSteps := 4) (seed := 1)

set_option veil.violationIsError false in
#model_check interpreted { installOrReuse := false } {} (sequential := true)

#simulate interpreted { installOrReuse := true } {} (numTraces := 32) (maxSteps := 4) (seed := 1)
#model_check interpreted { installOrReuse := true } {} (sequential := true)

end Cache
