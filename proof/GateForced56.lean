import EdgeBook
import CompiledGates7

namespace MalkisEdgeLedger
open MalkisBook MalkisStatic
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

noncomputable def e6143080229 : EdgeFact :=
  checked (some 14) g10133 g10123 (by decide)
noncomputable def e6143080231 : EdgeFact :=
  checked (some 16) g10133 g10123 (by decide)
noncomputable def e6143081153 : EdgeFact :=
  checked (some 13) g10133 g10148 (by decide)
noncomputable def e6143081157 : EdgeFact :=
  checked (some 17) g10133 g10148 (by decide)
noncomputable def e6149128564 : EdgeFact :=
  checked (some 33) g10143 g9751 (by decide)
noncomputable def e6149129412 : EdgeFact :=
  checked (some 30) g10143 g9774 (by decide)
noncomputable def e6149129416 : EdgeFact :=
  checked (some 34) g10143 g9774 (by decide)
noncomputable def e6149131364 : EdgeFact :=
  checked (some 21) g10143 g9827 (by decide)
noncomputable def e6149132249 : EdgeFact :=
  checked (some 18) g10143 g9851 (by decide)
noncomputable def e6149132253 : EdgeFact :=
  checked (some 22) g10143 g9851 (by decide)
noncomputable def e6149134972 : EdgeFact :=
  checked (some 3) g10143 g9925 (by decide)
noncomputable def e6149134992 : EdgeFact :=
  checked (some 23) g10143 g9925 (by decide)
noncomputable def e6149135004 : EdgeFact :=
  checked (some 35) g10143 g9925 (by decide)
noncomputable def e6149136860 : EdgeFact :=
  checked (some 4) g10143 g9976 (by decide)
noncomputable def e6149138330 : EdgeFact :=
  checked (some 31) g10143 g10015 (by decide)
noncomputable def e6149138332 : EdgeFact :=
  checked (some 33) g10143 g10015 (by decide)
noncomputable def e6149139539 : EdgeFact :=
  checked (some 19) g10143 g10048 (by decide)
noncomputable def e6149139541 : EdgeFact :=
  checked (some 21) g10143 g10048 (by decide)
noncomputable def e6149141518 : EdgeFact :=
  checked (some 0) g10143 g10102 (by decide)
noncomputable def e6149141521 : EdgeFact :=
  checked (some 3) g10143 g10102 (by decide)
noncomputable def e6149141538 : EdgeFact :=
  checked (some 20) g10143 g10102 (by decide)
noncomputable def e6149141541 : EdgeFact :=
  checked (some 23) g10143 g10102 (by decide)
noncomputable def e6149141550 : EdgeFact :=
  checked (some 32) g10143 g10102 (by decide)
noncomputable def e6149141553 : EdgeFact :=
  checked (some 35) g10143 g10102 (by decide)
noncomputable def e6149142297 : EdgeFact :=
  checked (some 2) g10143 g10123 (by decide)
noncomputable def e6149142299 : EdgeFact :=
  checked (some 4) g10143 g10123 (by decide)
noncomputable def e6149143221 : EdgeFact :=
  checked (some 1) g10143 g10148 (by decide)
noncomputable def e6149143225 : EdgeFact :=
  checked (some 5) g10143 g10148 (by decide)
noncomputable def e6152161158 : EdgeFact :=
  checked (some 33) g10148 g9793 (by decide)
noncomputable def e6152163995 : EdgeFact :=
  checked (some 21) g10148 g9870 (by decide)
noncomputable def e6152166018 : EdgeFact :=
  checked (some 9) g10148 g9925 (by decide)
noncomputable def e6152167907 : EdgeFact :=
  checked (some 11) g10148 g9976 (by decide)
noncomputable def e6152167919 : EdgeFact :=
  checked (some 23) g10148 g9976 (by decide)
noncomputable def e6152167931 : EdgeFact :=
  checked (some 35) g10148 g9976 (by decide)
noncomputable def e6152170110 : EdgeFact :=
  checked (some 31) g10148 g10035 (by decide)
noncomputable def e6152170112 : EdgeFact :=
  checked (some 33) g10148 g10035 (by decide)
noncomputable def e6152171319 : EdgeFact :=
  checked (some 19) g10148 g10068 (by decide)
noncomputable def e6152171321 : EdgeFact :=
  checked (some 21) g10148 g10068 (by decide)
noncomputable def e6152172565 : EdgeFact :=
  checked (some 7) g10148 g10102 (by decide)
noncomputable def e6152172567 : EdgeFact :=
  checked (some 9) g10148 g10102 (by decide)
noncomputable def e6152173343 : EdgeFact :=
  checked (some 8) g10148 g10123 (by decide)
noncomputable def e6152173346 : EdgeFact :=
  checked (some 11) g10148 g10123 (by decide)
noncomputable def e6152173355 : EdgeFact :=
  checked (some 20) g10148 g10123 (by decide)
noncomputable def e6152173358 : EdgeFact :=
  checked (some 23) g10148 g10123 (by decide)
noncomputable def e6152173367 : EdgeFact :=
  checked (some 32) g10148 g10123 (by decide)
noncomputable def e6152173370 : EdgeFact :=
  checked (some 35) g10148 g10123 (by decide)
noncomputable def e6152173550 : EdgeFact :=
  checked (some 30) g10148 g10128 (by decide)
noncomputable def e6152173554 : EdgeFact :=
  checked (some 34) g10148 g10128 (by decide)
noncomputable def e6152173723 : EdgeFact :=
  checked (some 18) g10148 g10133 (by decide)
noncomputable def e6152173727 : EdgeFact :=
  checked (some 22) g10148 g10133 (by decide)
noncomputable def e6152174081 : EdgeFact :=
  checked (some 6) g10148 g10143 (by decide)
noncomputable def e6152174085 : EdgeFact :=
  checked (some 10) g10148 g10143 (by decide)
noncomputable def findForced56 (x : Nat) : EdgeFact := (if x < 6149143221 then (if x < 6149136860 then (if x < 6149129416 then (if x < 6143081157 then (if x < 6143080231 then e6143080229 else (if x < 6143081153 then e6143080231 else e6143081153)) else (if x < 6149128564 then e6143081157 else (if x < 6149129412 then e6149128564 else e6149129412))) else (if x < 6149132253 then (if x < 6149131364 then e6149129416 else (if x < 6149132249 then e6149131364 else e6149132249)) else (if x < 6149134992 then (if x < 6149134972 then e6149132253 else e6149134972) else (if x < 6149135004 then e6149134992 else e6149135004)))) else (if x < 6149141521 then (if x < 6149139539 then (if x < 6149138330 then e6149136860 else (if x < 6149138332 then e6149138330 else e6149138332)) else (if x < 6149139541 then e6149139539 else (if x < 6149141518 then e6149139541 else e6149141518))) else (if x < 6149141550 then (if x < 6149141538 then e6149141521 else (if x < 6149141541 then e6149141538 else e6149141541)) else (if x < 6149142297 then (if x < 6149141553 then e6149141550 else e6149141553) else (if x < 6149142299 then e6149142297 else e6149142299))))) else (if x < 6152172567 then (if x < 6152167919 then (if x < 6152163995 then (if x < 6149143225 then e6149143221 else (if x < 6152161158 then e6149143225 else e6152161158)) else (if x < 6152166018 then e6152163995 else (if x < 6152167907 then e6152166018 else e6152167907))) else (if x < 6152170112 then (if x < 6152167931 then e6152167919 else (if x < 6152170110 then e6152167931 else e6152170110)) else (if x < 6152171321 then (if x < 6152171319 then e6152170112 else e6152171319) else (if x < 6152172565 then e6152171321 else e6152172565)))) else (if x < 6152173370 then (if x < 6152173355 then (if x < 6152173343 then e6152172567 else (if x < 6152173346 then e6152173343 else e6152173346)) else (if x < 6152173358 then e6152173355 else (if x < 6152173367 then e6152173358 else e6152173367))) else (if x < 6152173723 then (if x < 6152173550 then e6152173370 else (if x < 6152173554 then e6152173550 else e6152173554)) else (if x < 6152174081 then (if x < 6152173727 then e6152173723 else e6152173727) else (if x < 6152174085 then e6152174081 else e6152174085))))))
end MalkisEdgeLedger
