/* Python: give each logical create a stable ID the service deduplicates on.

from langgraph.func import entrypoint, task

@task
def create_ticket(request):
    return tickets.create(title=request["title"],
                          idempotency_key=request["operation_id"])

@entrypoint(checkpointer=checkpointer)  # durable checkpoint setup omitted
def file_ticket(request):
    return create_ticket(request).result()

# After an error, resume with file_ticket.invoke(None, config), same thread_id.
# The ticket API here is illustrative: it must honor the idempotency contract.
*/
module TicketFixed {
  // One logical request. `tickets` is what the external service has created.
  type Phase = Ready | Applied | Saved
  var phase: Phase
  var tickets: int

  action init = all { phase' = Ready, tickets' = 0 }

  // The receiver atomically creates a ticket or returns the previous result.
  action apply = all {
    phase == Ready, phase' = Applied,
    tickets' = if (tickets == 0) 1 else tickets,
  }

  // Losing the reply does not undo the service's write.
  action loseReply = all { phase == Applied, phase' = Ready, tickets' = tickets }
  action saveResult = all { phase == Applied, phase' = Saved, tickets' = tickets }
  action idle = all { phase == Saved, phase' = phase, tickets' = tickets }

  action step = any { apply, loseReply, saveResult, idle }
  invariant atMostOnce = tickets <= 1
}

/* Captured Quint 0.35.0 simulation

$ quint run ticket/TicketFixed.qnt --backend=typescript --max-samples=1 --max-steps=4 --seed=0xdedf
An example execution:

[State 0] { phase: Ready, tickets: 0 }

[State 1] { phase: Applied, tickets: 1 }

[State 2] { phase: Ready, tickets: 1 }

[State 3] { phase: Applied, tickets: 1 }

[State 4] { phase: Saved, tickets: 1 }

[ok] No violation found (12ms at 83 traces/second).
Checked invariants: atMostOnce
Trace length statistics: max=5, min=5, average=5.00
You may increase --max-samples and --max-steps.
Use --verbosity to produce more (or less) output.
Use --seed=0xdedf --backend=typescript to reproduce.
*/
