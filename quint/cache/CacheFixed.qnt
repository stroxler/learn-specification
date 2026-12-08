/* Python: a synchronized registry returns the same lock for the same key.

from threading import Lock

registry, registry_lock = {}, Lock()

def lock_for(key):
    with registry_lock:
        if key in registry:
            return registry[key]
    candidate = Lock()
    with registry_lock:
        return registry.setdefault(key, candidate)

# Each worker:
with lock_for("report"):
    update_report()
*/
module CacheFixed {
  pure val workers = Set(1, 2)
  var cached: int // 0 means empty; worker IDs stand for fresh lock identities.
  var started: Set[int]
  var pending: Set[int]
  var returned: Set[int]

  action init = all {
    cached' = 0, started' = Set(), pending' = Set(), returned' = Set(),
  }

  action lookup(w) = all {
    not(started.contains(w)), started' = started.union(Set(w)), cached' = cached,
    if (cached == 0) all { pending' = pending.union(Set(w)), returned' = returned }
    else all { pending' = pending, returned' = returned.union(Set(cached)) },
  }

  action finishMiss(w) = {
    // Even if both workers observed a miss, install-or-reuse is atomic.
    val chosen = if (cached == 0) w else cached
    all {
      pending.contains(w), pending' = pending.exclude(Set(w)), started' = started,
      cached' = chosen, returned' = returned.union(Set(chosen)),
    }
  }

  action idle = all {
    started == workers, pending == Set(),
    cached' = cached, started' = started, pending' = pending, returned' = returned,
  }
  action step = any {
    { nondet w = workers.oneOf() any { lookup(w), finishMiss(w) } },
    idle,
  }
  invariant oneLock = returned.size() <= 1
}

/* Captured Quint 0.35.0 simulation

$ quint run cache/CacheFixed.qnt --backend=typescript --max-samples=1 --max-steps=4 --seed=0xdec7
An example execution:

[State 0] { cached: 0, pending: Set(), returned: Set(), started: Set() }

[State 1] { cached: 0, pending: Set(2), returned: Set(), started: Set(2) }

[State 2] { cached: 0, pending: Set(1, 2), returned: Set(), started: Set(1, 2) }

[State 3] { cached: 2, pending: Set(1), returned: Set(2), started: Set(1, 2) }

[State 4] { cached: 2, pending: Set(), returned: Set(2), started: Set(1, 2) }

[ok] No violation found (16ms at 63 traces/second).
Checked invariants: oneLock
Trace length statistics: max=5, min=5, average=5.00
You may increase --max-samples and --max-steps.
Use --verbosity to produce more (or less) output.
Use --seed=0xdec7 --backend=typescript to reproduce.
*/
