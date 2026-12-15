module

public import Veil

/-!
Two PyTorch DDP ranks have one and two batches. Start after both finished
batch one. Without `model.join()`, the short rank can exit while the long rank
still needs it for gradient communication. With Join, it shadows that final
collective before exiting.

Runnable Python: `quint/ddp/uneven_ddp.py` and `quint/ddp/joined_ddp.py`.
-/

veil module DDP

param useJoin : Bool

enum ShortRank = {training, shadowing, exited}
enum LongRank = {ready, waiting, done}

individual short : ShortRank
individual long : LongRank

#gen_state

after_init {
  short := training
  long := ready
}

action exhaustInputs {
  require short = training
  short := if useJoin then shadowing else exited
}

action enterCollective {
  require long = ready
  long := waiting
}

action matchCollective {
  require short = shadowing ∧ long = waiting
  short := exited
  long := done
}

-- This catches a stranded rank, not the liveness claim that training eventually finishes.
safety [noStrandedRank] ¬ (short = exited ∧ long = waiting)

#gen_spec

set_option veil.violationIsError false in
#simulate interpreted { useJoin := false } {} (numTraces := 8) (maxSteps := 3) (seed := 1)

set_option veil.violationIsError false in
#model_check interpreted { useJoin := false } {} (sequential := true)

#simulate interpreted { useJoin := true } {} (numTraces := 8) (maxSteps := 3) (seed := 1)
#model_check interpreted { useJoin := true } {} (sequential := true)

end DDP
