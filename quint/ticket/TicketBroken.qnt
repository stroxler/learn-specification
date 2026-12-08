/* Python: a LangGraph task can replay an external write after a lost reply.

from langgraph.func import entrypoint, task

@task
def create_ticket(request):
    return tickets.create(title=request["title"])

@entrypoint(checkpointer=checkpointer)  # durable checkpoint setup omitted
def file_ticket(request):
    return create_ticket(request).result()

# After an error, resume with file_ticket.invoke(None, config), same thread_id.
*/
module TicketBroken {
  // One logical request. `tickets` is what the external service has created.
  type Phase = Ready | Applied | Saved
  var phase: Phase
  var tickets: int

  action init = all { phase' = Ready, tickets' = 0 }

  // Applied means the service acted but the workflow has not saved the result.
  action apply = all { phase == Ready, phase' = Applied, tickets' = tickets + 1 }

  // Losing the reply does not undo the service's write.
  action loseReply = all { phase == Applied, phase' = Ready, tickets' = tickets }
  action saveResult = all { phase == Applied, phase' = Saved, tickets' = tickets }
  action idle = all { phase == Saved, phase' = phase, tickets' = tickets }

  action step = any { apply, loseReply, saveResult, idle }
  invariant atMostOnce = tickets <= 1
}

/* Captured Quint 0.35.0 simulation

$ quint run ticket/TicketBroken.qnt --backend=typescript --max-samples=1 --max-steps=4 --seed=0xdedf
An example execution:

[State 0] { phase: Ready, tickets: 0 }

[State 1] { phase: Applied, tickets: 1 }

[State 2] { phase: Ready, tickets: 1 }

[State 3] { phase: Applied, tickets: 2 }

[violation] Found an issue (11ms at 91 traces/second).
  ❌ atMostOnce
Use --verbosity=3 to show executions.
Use --seed=0xdedf --backend=typescript to reproduce.
error: Invariant violated
*/
