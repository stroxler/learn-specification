# The Bugs Between the Lines

Three small Python examples for learning [Quint](https://quint-lang.org/). Each pair starts with a Python sketch, models the behavior that matters for one promise, and ends with a trace you can replay. You don't need to run Python, LangGraph, or PyTorch to follow the examples.

| Python example | Models | Promise |
| --- | --- | --- |
| **Free-threaded Python:** a thread-safe cache used as a lock registry. Concurrent misses can call the wrapped function twice, even with the GIL. | [Broken](cache/CacheBroken.qnt) · [Repaired](cache/CacheFixed.qnt) | Both callers get the same lock for a key. |
| **Restartable agents:** a checkpointed LangGraph task retries after an external write succeeds but its reply is lost. | [Broken](ticket/TicketBroken.qnt) · [Repaired](ticket/TicketFixed.qnt) | One logical request creates at most one ticket. |
| **Distributed training:** two PyTorch DDP ranks receive different numbers of batches. | [Broken](ddp/DDPBroken.qnt) · [Repaired](ddp/DDPFixed.qnt) | A rank never waits at a collective after its peer has exited. |

## Read a model

Start with the Python snippet and the `invariant` at the bottom of the module. Then look at `var` for the state, `init` for where the trace starts, and `step` for the actions Quint can choose from. An action describes one transition: `phase` is the current value, and `phase'` is its value after the step. `all` requires every clause; `any` offers alternative actions.

Start with the ticket example: the first write succeeds, the reply is lost, and a retry creates a second ticket. In the repaired model the same retry reuses the original ticket because the service honors a stable idempotency key.

## Replay a trace

From the repository root, `nix develop` enters the dev shell with Quint. To match the captured traces exactly, use Quint 0.35.0 (for example, replace `quint` below with `npx --yes @informalsystems/quint@0.35.0`). Run from this directory:

```sh
quint run ticket/TicketBroken.qnt --backend=typescript --max-samples=1 --max-steps=4 --seed=0xdedf
quint run ticket/TicketFixed.qnt --backend=typescript --max-samples=1 --max-steps=4 --seed=0xdedf
```

The broken run is expected to fail with `atMostOnce`; the repaired run follows the retry without duplicating the ticket. The cache and DDP files contain their own commands. One successful replay is not a proof: `quint verify ticket/TicketFixed.qnt --invariant=atMostOnce --max-steps=6` checks the invariant across all model executions up to a bound. These are checks of the models, not of the Python implementations.

## Run the DDP example on CPU

With a PyTorch installation that supports Gloo, run from this directory (`quint/`):

```sh
torchrun --standalone --nproc-per-node=2 ddp/uneven_ddp.py
torchrun --standalone --nproc-per-node=2 ddp/joined_ddp.py
```

In the first run, rank 0 exits after one batch and rank 1's second `backward()` cannot finish its collective (Gloo can report `Connection closed by peer`). In the second run, `model.join()` keeps rank 0 participating in the remaining DDP collectives, and both ranks print `done`. No optimizer is needed: `backward()` itself triggers the gradient communication.

Sources: [Python cache](https://docs.python.org/3/library/functools.html#functools.cache) · [LangGraph replay](https://docs.langchain.com/oss/python/langgraph/functional-api#resume-and-checkpointing) · [PyTorch DDP Join](https://docs.pytorch.org/tutorials/advanced/generic_join.html)
