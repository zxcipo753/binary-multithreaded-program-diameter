import SeedGroup0
import SeedGroup1
import SeedGroup2
import SeedGroup3
import SeedGroup4
import SeedGroup5
import SeedGroup6
import SeedGroup7
import SeedGroup8
import SeedGroup9
import SeedGroup10
import SeedGroup11
import SeedGroup12
import SeedGroup13
import SeedGroup14
import SeedGroup15
import SeedGroup16
import SeedGroup17
import SeedGroup18
import SeedGroup19
import SeedGroup20
import SeedGroup21
import SeedGroup22
import SeedGroup23
import SeedGroup24
import SeedGroup25
import SeedGroup26
import SeedGroup27
import SeedGroup28
import SeedGroup29
import SeedGroup30
import SeedGroup31
import SeedGroup32
import SeedGroup33
import SeedGroup34
import SeedGroup35
import SeedGroup36
import SeedGroup37
import SeedGroup38

namespace MalkisSeedBank
open MalkisTrace MalkisTapes MalkisCounters MalkisSeedRows
def lookup (x : Nat) : Item := (if x < 150 then (if x < 25 then (if x < 12 then (if x < 6 then (if x < 4 then find0 x else find1 x) else (if x < 9 then find2 x else find3 x)) else (if x < 17 then (if x < 14 then find4 x else find5 x) else (if x < 20 then find6 x else (if x < 22 then find7 x else find8 x)))) else (if x < 78 then (if x < 30 then (if x < 28 then find9 x else find10 x) else (if x < 46 then find11 x else (if x < 60 then find12 x else find13 x))) else (if x < 106 then (if x < 90 then find14 x else find15 x) else (if x < 122 then find16 x else (if x < 134 then find17 x else find18 x))))) else (if x < 658 then (if x < 218 then (if x < 180 then (if x < 160 then find19 x else find20 x) else (if x < 190 then find21 x else (if x < 206 then find22 x else find23 x))) else (if x < 358 then (if x < 330 then find24 x else find25 x) else (if x < 456 then find26 x else (if x < 550 then find27 x else find28 x)))) else (if x < 1308 then (if x < 976 then (if x < 774 then find29 x else find30 x) else (if x < 996 then find31 x else (if x < 1292 then find32 x else find33 x))) else (if x < 1628 then (if x < 1612 then find34 x else find35 x) else (if x < 1932 then find36 x else (if x < 1948 then find37 x else find38 x))))))
private abbrev CompleteRow (u : Nat) := ∀ (d : Fin 10) (s : Fin 16) (v : Bool),
  fold 5 u d.val=(u,d.val) → (v=true → u+d.val=0 ∧ (cfg s).1=false) →
  (lookup (number (u,d.val,s,v))).q=(u,d.val,s,v)
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
private theorem row0 : CompleteRow 0 := by decide
private theorem row1 : CompleteRow 1 := by decide
private theorem row2 : CompleteRow 2 := by decide
private theorem row3 : CompleteRow 3 := by decide
private theorem row4 : CompleteRow 4 := by decide
private theorem row5 : CompleteRow 5 := by decide
private theorem row6 : CompleteRow 6 := by decide
private theorem row7 : CompleteRow 7 := by decide
private theorem row8 : CompleteRow 8 := by decide
private theorem row9 : CompleteRow 9 := by decide
theorem all_seeds : MalkisLaneFrontier.LaneSeeds := fromFinite (by
  intro u d s v fold visit
  have row : CompleteRow u.val := by
    fin_cases u
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
  have eq := row d s v fold visit
  exact eq ▸ (lookup (number (u.val,d.val,s,v))).valid)
#print axioms all_seeds
end MalkisSeedBank
