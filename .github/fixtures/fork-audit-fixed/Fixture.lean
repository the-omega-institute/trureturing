namespace ForkAudit

def readout (state : Bool) : List Bool := [state]

theorem historical : True := True.intro

theorem result : ∀ state : Bool, readout state = [state] := fun _ => rfl

private theorem hidden : True := True.intro

end ForkAudit
