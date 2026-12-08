/* Python: a thread-safe cache is not a per-key lock registry.

from functools import cache
from threading import Lock

@cache
def lock_for(key):
    return Lock()

# Each worker:
with lock_for("report"):
    update_report()
*/
module CacheBroken {
  pure val workers = Set(1, 2)
  var cached: int // 0 means empty; worker IDs stand for fresh lock identities.
  var started: Set[int]
  var pending: Set[int]
  var returned: Set[int]

  action init = all {
    cached' = 0, started' = Set(), pending' = Set(), returned' = Set(),
  }

  // A hit returns the cached lock. A miss lets another worker run first.
  action lookup(w) = all {
    not(started.contains(w)), started' = started.union(Set(w)), cached' = cached,
    if (cached == 0) all { pending' = pending.union(Set(w)), returned' = returned }
    else all { pending' = pending, returned' = returned.union(Set(cached)) },
  }

  action finishMiss(w) = {
    val chosen = w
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

$ quint run cache/CacheBroken.qnt --backend=typescript --max-samples=1 --max-steps=4 --seed=0xdec7
An example execution:

[State 0] { cached: 0, pending: Set(), returned: Set(), started: Set() }

[State 1] { cached: 0, pending: Set(2), returned: Set(), started: Set(2) }

[State 2] { cached: 0, pending: Set(1, 2), returned: Set(), started: Set(1, 2) }

[State 3] { cached: 2, pending: Set(1), returned: Set(2), started: Set(1, 2) }

[State 4] { cached: 1, pending: Set(), returned: Set(1, 2), started: Set(1, 2) }

[violation] Found an issue (17ms at 59 traces/second).
  ❌ oneLock
Use --verbosity=3 to show executions.
Use --seed=0xdec7 --backend=typescript to reproduce.
error: Invariant violated
*/
