import StaticGate
import Lean.Elab.Command

namespace MalkisGateBuilder
open Lean Elab Command

def gateName (n : Nat) := mkIdent (Name.mkSimple ("g" ++ toString n))
def numeral (n : Nat) := Syntax.mkNumLit (toString n)

elab "compile_malkis_gates " start:num " through " stop:num : command => do
  for i in [start.getNat:stop.getNat+1] do
    let word := MalkisPackets.unpack MalkisData.nodes 36 i
    let a := (word >>> 6) % 16384
    let b := (word >>> 20) % 16384
    let k := word % 64
    let lhs := gateName (i+2)
    let lo := gateName a
    let hi := gateName b
    let cmd ← `(command| noncomputable def $lhs : MalkisCircuit.Gate $(numeral (i+2)) :=
      MalkisCircuit.join $(numeral i) $(numeral k) $(numeral a) $(numeral b) (by decide) $lo $hi)
    elabCommand cmd

end MalkisGateBuilder
