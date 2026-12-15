module

public import Veil

/-!
A checkpointed LangGraph task can replay a successful external write when
its reply gets lost before the result is saved. This model follows one logical
request. The repair assumes the receiver honors a stable idempotency key.

Python sketches: `quint/ticket/TicketBroken.qnt` and `quint/ticket/TicketFixed.qnt`.
-/

veil module Ticket

param deduplicate : Bool

enum Phase = {ready, applied, saved}

individual phase : Phase
individual tickets : Nat

#gen_state

after_init {
  phase := ready
  tickets := 0
}

action applyRequest {
  require phase = ready
  phase := applied
  -- The idempotent service creates a ticket only on the first call for this key.
  if !deduplicate || tickets == 0 then
    tickets := tickets + 1
}

action loseReply {
  require phase = applied
  -- The workflow forgets the result; the external write isn't undone.
  phase := ready
}

action saveResult {
  require phase = applied
  phase := saved
}

safety [atMostOnce] tickets ≤ 1

#gen_spec

set_option veil.violationIsError false in
#simulate interpreted { deduplicate := false } {} (numTraces := 16) (maxSteps := 4) (seed := 1)

-- The broken counter is unbounded, but the search stops at the first duplicate.
set_option veil.violationIsError false in
#model_check interpreted { deduplicate := false } {} (sequential := true)

#simulate interpreted { deduplicate := true } {} (numTraces := 16) (maxSteps := 4) (seed := 1)
#model_check interpreted { deduplicate := true } {} (sequential := true)

end Ticket
