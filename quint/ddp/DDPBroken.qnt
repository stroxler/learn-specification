/* Python (uneven_ddp.py): plain DDP with uneven inputs.

import torch
import torch.distributed as dist
from torch.nn.parallel import DistributedDataParallel as DDP

dist.init_process_group("gloo")
rank = dist.get_rank()
model = DDP(torch.nn.Linear(1, 1))
for batch in range(1 + rank):  # rank 0: one batch; rank 1: two
    print(f"rank {rank}: batch {batch + 1}", flush=True)
    model(torch.ones(1, 1)).sum().backward()
print(f"rank {rank}: done", flush=True)
dist.destroy_process_group()
*/
module DDPBroken {
  type ShortRank = Training | Exited
  type LongRank = Ready | Waiting | Done
  var short: ShortRank
  var long: LongRank

  // Start just after both ranks finished the first batch.
  action init = all { short' = Training, long' = Ready }
  action exhaustInputs = all { short == Training, short' = Exited, long' = long }
  action enterCollective = all { long == Ready, long' = Waiting, short' = short }
  val stranded = short == Exited and long == Waiting

  // Keep the stuck state in the trace: no action can finish the collective.
  action idle = all { stranded, short' = short, long' = long }
  action step = any { exhaustInputs, enterCollective, idle }
  invariant noStrandedRank = not(stranded)
}

/* Captured Quint 0.35.0 simulation

$ quint run ddp/DDPBroken.qnt --backend=typescript --max-samples=1 --max-steps=3 --seed=0xdec8
An example execution:

[State 0] { long: Ready, short: Training }

[State 1] { long: Ready, short: Exited }

[State 2] { long: Waiting, short: Exited }

[violation] Found an issue (11ms at 91 traces/second).
  ❌ noStrandedRank
Use --verbosity=3 to show executions.
Use --seed=0xdec8 --backend=typescript to reproduce.
error: Invariant violated
*/
