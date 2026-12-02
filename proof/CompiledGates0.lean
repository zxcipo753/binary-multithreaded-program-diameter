import BuildStaticGates

namespace MalkisStatic
set_option exponentiation.threshold 20000
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def g0 := MalkisCircuit.zero
def g1 := MalkisCircuit.unit
compile_malkis_gates 0 through 19
end MalkisStatic
