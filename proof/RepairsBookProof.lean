import RepairCase0101
import RepairCase0102
import RepairCase0103
import RepairCase0110
import RepairCase0112
import RepairCase0113
import RepairCase0220
import RepairCase0221
import RepairCase0223
import RepairCase0230
import RepairCase0231
import RepairCase0232
import RepairCase0320
import RepairCase0321
import RepairCase0323
import RepairCase0330
import RepairCase0331
import RepairCase0332
import RepairCase1001
import RepairCase1002
import RepairCase1003
import RepairCase1010
import RepairCase1012
import RepairCase1013
import RepairCase1220
import RepairCase1221
import RepairCase1223
import RepairCase1230
import RepairCase1231
import RepairCase1232
import RepairCase1320
import RepairCase1321
import RepairCase1323
import RepairCase1330
import RepairCase1331
import RepairCase1332

namespace MalkisRepairCases
open MalkisRepairRead MalkisTrace MalkisFlux MalkisEncoding MalkisPoolBound
structure Item where
  e : Edge
  f : Edge
  valid : ForPair e f
def p0101 : Item := ⟨(st 0,st 1),(st 0,st 1),MalkisRepairCase0101.proved⟩
def p0102 : Item := ⟨(st 0,st 1),(st 0,st 2),MalkisRepairCase0102.proved⟩
def p0103 : Item := ⟨(st 0,st 1),(st 0,st 3),MalkisRepairCase0103.proved⟩
def p0110 : Item := ⟨(st 0,st 1),(st 1,st 0),MalkisRepairCase0110.proved⟩
def p0112 : Item := ⟨(st 0,st 1),(st 1,st 2),MalkisRepairCase0112.proved⟩
def p0113 : Item := ⟨(st 0,st 1),(st 1,st 3),MalkisRepairCase0113.proved⟩
def p0220 : Item := ⟨(st 0,st 2),(st 2,st 0),MalkisRepairCase0220.proved⟩
def p0221 : Item := ⟨(st 0,st 2),(st 2,st 1),MalkisRepairCase0221.proved⟩
def p0223 : Item := ⟨(st 0,st 2),(st 2,st 3),MalkisRepairCase0223.proved⟩
def p0230 : Item := ⟨(st 0,st 2),(st 3,st 0),MalkisRepairCase0230.proved⟩
def p0231 : Item := ⟨(st 0,st 2),(st 3,st 1),MalkisRepairCase0231.proved⟩
def p0232 : Item := ⟨(st 0,st 2),(st 3,st 2),MalkisRepairCase0232.proved⟩
def p0320 : Item := ⟨(st 0,st 3),(st 2,st 0),MalkisRepairCase0320.proved⟩
def p0321 : Item := ⟨(st 0,st 3),(st 2,st 1),MalkisRepairCase0321.proved⟩
def p0323 : Item := ⟨(st 0,st 3),(st 2,st 3),MalkisRepairCase0323.proved⟩
def p0330 : Item := ⟨(st 0,st 3),(st 3,st 0),MalkisRepairCase0330.proved⟩
def p0331 : Item := ⟨(st 0,st 3),(st 3,st 1),MalkisRepairCase0331.proved⟩
def p0332 : Item := ⟨(st 0,st 3),(st 3,st 2),MalkisRepairCase0332.proved⟩
def p1001 : Item := ⟨(st 1,st 0),(st 0,st 1),MalkisRepairCase1001.proved⟩
def p1002 : Item := ⟨(st 1,st 0),(st 0,st 2),MalkisRepairCase1002.proved⟩
def p1003 : Item := ⟨(st 1,st 0),(st 0,st 3),MalkisRepairCase1003.proved⟩
def p1010 : Item := ⟨(st 1,st 0),(st 1,st 0),MalkisRepairCase1010.proved⟩
def p1012 : Item := ⟨(st 1,st 0),(st 1,st 2),MalkisRepairCase1012.proved⟩
def p1013 : Item := ⟨(st 1,st 0),(st 1,st 3),MalkisRepairCase1013.proved⟩
def p1220 : Item := ⟨(st 1,st 2),(st 2,st 0),MalkisRepairCase1220.proved⟩
def p1221 : Item := ⟨(st 1,st 2),(st 2,st 1),MalkisRepairCase1221.proved⟩
def p1223 : Item := ⟨(st 1,st 2),(st 2,st 3),MalkisRepairCase1223.proved⟩
def p1230 : Item := ⟨(st 1,st 2),(st 3,st 0),MalkisRepairCase1230.proved⟩
def p1231 : Item := ⟨(st 1,st 2),(st 3,st 1),MalkisRepairCase1231.proved⟩
def p1232 : Item := ⟨(st 1,st 2),(st 3,st 2),MalkisRepairCase1232.proved⟩
def p1320 : Item := ⟨(st 1,st 3),(st 2,st 0),MalkisRepairCase1320.proved⟩
def p1321 : Item := ⟨(st 1,st 3),(st 2,st 1),MalkisRepairCase1321.proved⟩
def p1323 : Item := ⟨(st 1,st 3),(st 2,st 3),MalkisRepairCase1323.proved⟩
def p1330 : Item := ⟨(st 1,st 3),(st 3,st 0),MalkisRepairCase1330.proved⟩
def p1331 : Item := ⟨(st 1,st 3),(st 3,st 1),MalkisRepairCase1331.proved⟩
def p1332 : Item := ⟨(st 1,st 3),(st 3,st 2),MalkisRepairCase1332.proved⟩
def search (x : Nat) : Item := (if x < 65 then (if x < 44 then (if x < 22 then (if x < 19 then (if x < 18 then p0101 else p0102) else (if x < 20 then p0103 else p0110)) else (if x < 40 then (if x < 23 then p0112 else p0113) else (if x < 41 then p0220 else (if x < 43 then p0221 else p0223)))) else (if x < 57 then (if x < 46 then (if x < 45 then p0230 else p0231) else (if x < 56 then p0232 else p0320)) else (if x < 60 then (if x < 59 then p0321 else p0323) else (if x < 61 then p0330 else (if x < 62 then p0331 else p0332))))) else (if x < 108 then (if x < 70 then (if x < 67 then (if x < 66 then p1001 else p1002) else (if x < 68 then p1003 else p1010)) else (if x < 104 then (if x < 71 then p1012 else p1013) else (if x < 105 then p1220 else (if x < 107 then p1221 else p1223)))) else (if x < 121 then (if x < 110 then (if x < 109 then p1230 else p1231) else (if x < 120 then p1232 else p1320)) else (if x < 124 then (if x < 123 then p1321 else p1323) else (if x < 125 then p1330 else (if x < 126 then p1331 else p1332))))))
def find (e f : Edge) := search (((digit e.1*4+digit e.2)*4+digit f.1)*4+digit f.2)
private theorem ids : ∀ e f : Edge, e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 → (find e f).e=e ∧ (find e f).f=f := by decide
theorem all_repairs : Repairs := by
  intro m hm h hh j hj v l e f he hf start link
  obtain ⟨u,w⟩ := ids e f he hf start link
  have ok := (find e f).valid
  rw [u,w] at ok
  exact ok ⟨m,by omega⟩ ⟨h,by omega⟩ v l j hj
#print axioms all_repairs
end MalkisRepairCases
