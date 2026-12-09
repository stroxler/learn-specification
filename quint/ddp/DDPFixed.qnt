/* Python (joined_ddp.py): the exhausted rank joins the remaining DDP collectives.

import torch
import torch.distributed as dist
from torch.nn.parallel import DistributedDataParallel as DDP

dist.init_process_group("gloo")
rank = dist.get_rank()
model = DDP(torch.nn.Linear(1, 1))
with model.join():
    for batch in range(1 + rank):  # rank 0: one batch; rank 1: two
        print(f"rank {rank}: batch {batch + 1}", flush=True)
        model(torch.ones(1, 1)).sum().backward()
print(f"rank {rank}: done", flush=True)
dist.destroy_process_group()
*/
module DDPFixed {
  type ShortRank = Training | Shadowing | Exited
  type LongRank = Ready | Waiting | Done
  var short: ShortRank
  var long: LongRank

  // Start just after both ranks finished the first batch.
  action init = all { short' = Training, long' = Ready }
  action exhaustInputs = all { short == Training, short' = Shadowing, long' = long }
  action enterCollective = all { long == Ready, long' = Waiting, short' = short }
  action matchCollective = all {
    short == Shadowing, long == Waiting,
    short' = Exited, long' = Done,
  }
  val stranded = short == Exited and long == Waiting

  action idle = all { long == Done, short' = short, long' = long }
  action step = any { exhaustInputs, enterCollective, matchCollective, idle }
  invariant noStrandedRank = not(stranded)
}

/* Captured Quint 0.35.0 simulation

$ quint run ddp/DDPFixed.qnt --backend=typescript --max-samples=1 --max-steps=3 --seed=0xdec8
An example execution:

[State 0] { long: Ready, short: Training }

[State 1] { long: Ready, short: Shadowing }

[State 2] { long: Waiting, short: Shadowing }

[State 3] { long: Done, short: Exited }

[ok] No violation found (12ms at 83 traces/second).
Checked invariants: noStrandedRank
Trace length statistics: max=4, min=4, average=4.00
You may increase --max-samples and --max-steps.
Use --verbosity to produce more (or less) output.
Use --seed=0xdec8 --backend=typescript to reproduce.
*/
