import SeedBoundaryProof
namespace MalkisSeedBank
open MalkisSeedRows
structure Item where
  q : Target
  valid : SeedAt q
def number (q : Target) := 2*(16*(q.1*10+q.2.1)+q.2.2.1.val)+q.2.2.2.toNat
end MalkisSeedBank
