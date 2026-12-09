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
