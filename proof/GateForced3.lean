import EdgeBook
import CompiledGates3

namespace MalkisEdgeLedger
open MalkisBook MalkisStatic
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

noncomputable def e1711433820 : EdgeFact :=
  checked (some 4) g2823 g2936 (by decide)
noncomputable def e1711434634 : EdgeFact :=
  checked (some 4) g2823 g2958 (by decide)
noncomputable def e1711441221 : EdgeFact :=
  checked (some 5) g2823 g3136 (by decide)
noncomputable def e1711452184 : EdgeFact :=
  checked (some 16) g2823 g3432 (by decide)
noncomputable def e1711457179 : EdgeFact :=
  checked (some 16) g2823 g3567 (by decide)
noncomputable def e1711464802 : EdgeFact :=
  checked (some 17) g2823 g3773 (by decide)
noncomputable def e1779859315 : EdgeFact :=
  checked (some 30) g2936 g881 (by decide)
noncomputable def e1779862128 : EdgeFact :=
  checked (some 31) g2936 g957 (by decide)
noncomputable def e1779910721 : EdgeFact :=
  checked (some 6) g2936 g2271 (by decide)
noncomputable def e1779931146 : EdgeFact :=
  checked (some 7) g2936 g2823 (by decide)
noncomputable def e1779942728 : EdgeFact :=
  checked (some 8) g2936 g3136 (by decide)
noncomputable def e1779942732 : EdgeFact :=
  checked (some 12) g2936 g3136 (by decide)
noncomputable def e1779942752 : EdgeFact :=
  checked (some 32) g2936 g3136 (by decide)
noncomputable def e1779970372 : EdgeFact :=
  checked (some 13) g2936 g3883 (by decide)
noncomputable def e1779975331 : EdgeFact :=
  checked (some 14) g2936 g4017 (by decide)
noncomputable def e1793196705 : EdgeFact :=
  checked (some 30) g2958 g903 (by decide)
noncomputable def e1793198704 : EdgeFact :=
  checked (some 31) g2958 g957 (by decide)
noncomputable def e1793259100 : EdgeFact :=
  checked (some 6) g2958 g2590 (by decide)
noncomputable def e1793267722 : EdgeFact :=
  checked (some 7) g2958 g2823 (by decide)
noncomputable def e1793279304 : EdgeFact :=
  checked (some 8) g2958 g3136 (by decide)
noncomputable def e1793279308 : EdgeFact :=
  checked (some 12) g2958 g3136 (by decide)
noncomputable def e1793279328 : EdgeFact :=
  checked (some 32) g2958 g3136 (by decide)
noncomputable def e1793307762 : EdgeFact :=
  checked (some 13) g2958 g3905 (by decide)
noncomputable def e1793311907 : EdgeFact :=
  checked (some 14) g2958 g4017 (by decide)
noncomputable def e1901100918 : EdgeFact :=
  checked (some 33) g3136 g881 (by decide)
noncomputable def e1901101732 : EdgeFact :=
  checked (some 33) g3136 g903 (by decide)
noncomputable def e1901103731 : EdgeFact :=
  checked (some 34) g3136 g957 (by decide)
noncomputable def e1901152324 : EdgeFact :=
  checked (some 9) g3136 g2271 (by decide)
noncomputable def e1901164127 : EdgeFact :=
  checked (some 9) g3136 g2590 (by decide)
noncomputable def e1901172749 : EdgeFact :=
  checked (some 10) g3136 g2823 (by decide)
noncomputable def e1901176931 : EdgeFact :=
  checked (some 11) g3136 g2936 (by decide)
noncomputable def e1901176935 : EdgeFact :=
  checked (some 15) g3136 g2936 (by decide)
noncomputable def e1901176955 : EdgeFact :=
  checked (some 35) g3136 g2936 (by decide)
noncomputable def e1901177745 : EdgeFact :=
  checked (some 11) g3136 g2958 (by decide)
noncomputable def e1901177749 : EdgeFact :=
  checked (some 15) g3136 g2958 (by decide)
noncomputable def e1901177769 : EdgeFact :=
  checked (some 35) g3136 g2958 (by decide)
noncomputable def e1901211975 : EdgeFact :=
  checked (some 16) g3136 g3883 (by decide)
noncomputable def e1901212789 : EdgeFact :=
  checked (some 16) g3136 g3905 (by decide)
noncomputable def e1901216934 : EdgeFact :=
  checked (some 17) g3136 g4017 (by decide)
noncomputable def e2080549842 : EdgeFact :=
  checked (some 30) g3432 g1188 (by decide)
noncomputable def e2080564014 : EdgeFact :=
  checked (some 31) g3432 g1571 (by decide)
noncomputable def e2080589901 : EdgeFact :=
  checked (some 18) g3432 g2271 (by decide)
noncomputable def e2080610326 : EdgeFact :=
  checked (some 19) g3432 g2823 (by decide)
noncomputable def e2080645457 : EdgeFact :=
  checked (some 0) g3432 g3773 (by decide)
noncomputable def e2080645477 : EdgeFact :=
  checked (some 20) g3432 g3773 (by decide)
noncomputable def e2080645489 : EdgeFact :=
  checked (some 32) g3432 g3773 (by decide)
noncomputable def e2080649528 : EdgeFact :=
  checked (some 1) g3432 g3883 (by decide)
noncomputable def e2080654487 : EdgeFact :=
  checked (some 2) g3432 g4017 (by decide)
noncomputable def e2162394286 : EdgeFact :=
  checked (some 30) g3567 g1360 (by decide)
noncomputable def e2162402094 : EdgeFact :=
  checked (some 31) g3567 g1571 (by decide)
noncomputable def e2162439784 : EdgeFact :=
  checked (some 18) g3567 g2590 (by decide)
noncomputable def e2162448406 : EdgeFact :=
  checked (some 19) g3567 g2823 (by decide)
noncomputable def e2162483537 : EdgeFact :=
  checked (some 0) g3567 g3773 (by decide)
noncomputable def e2162483557 : EdgeFact :=
  checked (some 20) g3567 g3773 (by decide)
noncomputable def e2162483569 : EdgeFact :=
  checked (some 32) g3567 g3773 (by decide)
noncomputable def e2162488422 : EdgeFact :=
  checked (some 1) g3567 g3905 (by decide)
noncomputable def e2162492567 : EdgeFact :=
  checked (some 2) g3567 g4017 (by decide)
noncomputable def e2287266773 : EdgeFact :=
  checked (some 33) g3773 g1188 (by decide)
noncomputable def e2287273137 : EdgeFact :=
  checked (some 33) g3773 g1360 (by decide)
noncomputable def e2287280945 : EdgeFact :=
  checked (some 34) g3773 g1571 (by decide)
noncomputable def e2287306832 : EdgeFact :=
  checked (some 21) g3773 g2271 (by decide)
noncomputable def e2287318635 : EdgeFact :=
  checked (some 21) g3773 g2590 (by decide)
noncomputable def e2287327257 : EdgeFact :=
  checked (some 22) g3773 g2823 (by decide)
noncomputable def e2287349771 : EdgeFact :=
  checked (some 3) g3773 g3432 (by decide)
noncomputable def findForced3 (x : Nat) : EdgeFact := (if x < 1901176955 then (if x < 1793198704 then (if x < 1779910721 then (if x < 1711457179 then (if x < 1711441221 then (if x < 1711434634 then e1711433820 else e1711434634) else (if x < 1711452184 then e1711441221 else e1711452184)) else (if x < 1779859315 then (if x < 1711464802 then e1711457179 else e1711464802) else (if x < 1779862128 then e1779859315 else e1779862128))) else (if x < 1779942752 then (if x < 1779942728 then (if x < 1779931146 then e1779910721 else e1779931146) else (if x < 1779942732 then e1779942728 else e1779942732)) else (if x < 1779975331 then (if x < 1779970372 then e1779942752 else e1779970372) else (if x < 1793196705 then e1779975331 else e1793196705)))) else (if x < 1901100918 then (if x < 1793279308 then (if x < 1793267722 then (if x < 1793259100 then e1793198704 else e1793259100) else (if x < 1793279304 then e1793267722 else e1793279304)) else (if x < 1793307762 then (if x < 1793279328 then e1793279308 else e1793279328) else (if x < 1793311907 then e1793307762 else e1793311907))) else (if x < 1901164127 then (if x < 1901103731 then (if x < 1901101732 then e1901100918 else e1901101732) else (if x < 1901152324 then e1901103731 else e1901152324)) else (if x < 1901176931 then (if x < 1901172749 then e1901164127 else e1901172749) else (if x < 1901176935 then e1901176931 else e1901176935))))) else (if x < 2162394286 then (if x < 2080564014 then (if x < 1901211975 then (if x < 1901177749 then (if x < 1901177745 then e1901176955 else e1901177745) else (if x < 1901177769 then e1901177749 else e1901177769)) else (if x < 1901216934 then (if x < 1901212789 then e1901211975 else e1901212789) else (if x < 2080549842 then e1901216934 else e2080549842))) else (if x < 2080645477 then (if x < 2080610326 then (if x < 2080589901 then e2080564014 else e2080589901) else (if x < 2080645457 then e2080610326 else e2080645457)) else (if x < 2080649528 then (if x < 2080645489 then e2080645477 else e2080645489) else (if x < 2080654487 then e2080649528 else e2080654487)))) else (if x < 2162492567 then (if x < 2162483537 then (if x < 2162439784 then (if x < 2162402094 then e2162394286 else e2162402094) else (if x < 2162448406 then e2162439784 else e2162448406)) else (if x < 2162483569 then (if x < 2162483557 then e2162483537 else e2162483557) else (if x < 2162488422 then e2162483569 else e2162488422))) else (if x < 2287306832 then (if x < 2287273137 then (if x < 2287266773 then e2162492567 else e2287266773) else (if x < 2287280945 then e2287273137 else e2287280945)) else (if x < 2287327257 then (if x < 2287318635 then e2287306832 else e2287318635) else (if x < 2287349771 then e2287327257 else e2287349771))))))
end MalkisEdgeLedger
