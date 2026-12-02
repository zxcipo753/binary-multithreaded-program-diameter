import RootCover0
import RootCover1
import RootCover2
import RootCover3
import FlatPoolMeaning
namespace MalkisRootCover
open MalkisPool MalkisPoolReduction MalkisGrid MalkisPackets MalkisData
structure CertifiedRoot where
  id : Nat
  checked : MalkisFlat.test 36 id 0 = true
def catalogue : Array CertifiedRoot := #[⟨1, checked1⟩, ⟨325, checked325⟩, ⟨701, checked701⟩, ⟨881, checked881⟩, ⟨903, checked903⟩, ⟨957, checked957⟩, ⟨1188, checked1188⟩, ⟨1360, checked1360⟩, ⟨1571, checked1571⟩, ⟨1692, checked1692⟩, ⟨1714, checked1714⟩, ⟨1859, checked1859⟩, ⟨2271, checked2271⟩, ⟨2590, checked2590⟩, ⟨2823, checked2823⟩, ⟨2936, checked2936⟩, ⟨2958, checked2958⟩, ⟨3136, checked3136⟩, ⟨3432, checked3432⟩, ⟨3567, checked3567⟩, ⟨3773, checked3773⟩, ⟨3883, checked3883⟩, ⟨3905, checked3905⟩, ⟨4017, checked4017⟩, ⟨4077, checked4077⟩, ⟨4104, checked4104⟩, ⟨4134, checked4134⟩, ⟨4253, checked4253⟩, ⟨4310, checked4310⟩, ⟨4395, checked4395⟩, ⟨4480, checked4480⟩, ⟨4569, checked4569⟩, ⟨4626, checked4626⟩, ⟨4717, checked4717⟩, ⟨4795, checked4795⟩, ⟨4888, checked4888⟩, ⟨4938, checked4938⟩, ⟨5011, checked5011⟩, ⟨5047, checked5047⟩, ⟨5139, checked5139⟩, ⟨5159, checked5159⟩, ⟨5211, checked5211⟩, ⟨5280, checked5280⟩, ⟨5315, checked5315⟩, ⟨5360, checked5360⟩, ⟨5414, checked5414⟩, ⟨5477, checked5477⟩, ⟨5546, checked5546⟩, ⟨5591, checked5591⟩, ⟨5644, checked5644⟩, ⟨5704, checked5704⟩, ⟨5773, checked5773⟩, ⟨5814, checked5814⟩, ⟨5879, checked5879⟩, ⟨5907, checked5907⟩, ⟨5976, checked5976⟩, ⟨6002, checked6002⟩, ⟨6026, checked6026⟩, ⟨6060, checked6060⟩, ⟨6098, checked6098⟩, ⟨6120, checked6120⟩, ⟨6173, checked6173⟩, ⟨6215, checked6215⟩, ⟨6249, checked6249⟩, ⟨6274, checked6274⟩, ⟨6325, checked6325⟩, ⟨6370, checked6370⟩, ⟨6408, checked6408⟩, ⟨6444, checked6444⟩, ⟨6466, checked6466⟩, ⟨6506, checked6506⟩, ⟨6529, checked6529⟩, ⟨6543, checked6543⟩, ⟨6575, checked6575⟩, ⟨6590, checked6590⟩, ⟨6604, checked6604⟩, ⟨6636, checked6636⟩, ⟨6654, checked6654⟩, ⟨6681, checked6681⟩, ⟨6689, checked6689⟩, ⟨6703, checked6703⟩, ⟨6720, checked6720⟩, ⟨6733, checked6733⟩, ⟨6746, checked6746⟩, ⟨6754, checked6754⟩, ⟨6757, checked6757⟩, ⟨6812, checked6812⟩, ⟨6843, checked6843⟩, ⟨6891, checked6891⟩, ⟨6948, checked6948⟩, ⟨7002, checked7002⟩, ⟨7065, checked7065⟩, ⟨7116, checked7116⟩, ⟨7171, checked7171⟩, ⟨7231, checked7231⟩, ⟨7295, checked7295⟩, ⟨7343, checked7343⟩, ⟨7408, checked7408⟩, ⟨7453, checked7453⟩, ⟨7518, checked7518⟩, ⟨7566, checked7566⟩, ⟨7598, checked7598⟩, ⟨7612, checked7612⟩, ⟨7623, checked7623⟩, ⟨7641, checked7641⟩, ⟨7673, checked7673⟩, ⟨7690, checked7690⟩, ⟨7706, checked7706⟩, ⟨7724, checked7724⟩, ⟨7752, checked7752⟩, ⟨7769, checked7769⟩, ⟨7785, checked7785⟩, ⟨7799, checked7799⟩, ⟨7820, checked7820⟩, ⟨7835, checked7835⟩, ⟨7853, checked7853⟩, ⟨7869, checked7869⟩, ⟨7880, checked7880⟩, ⟨7891, checked7891⟩, ⟨7907, checked7907⟩, ⟨7936, checked7936⟩, ⟨7950, checked7950⟩, ⟨7964, checked7964⟩, ⟨7980, checked7980⟩, ⟨8006, checked8006⟩, ⟨8020, checked8020⟩, ⟨8034, checked8034⟩, ⟨8047, checked8047⟩, ⟨8066, checked8066⟩, ⟨8081, checked8081⟩, ⟨8091, checked8091⟩, ⟨8106, checked8106⟩, ⟨8116, checked8116⟩, ⟨8126, checked8126⟩, ⟨8142, checked8142⟩, ⟨8166, checked8166⟩, ⟨8179, checked8179⟩, ⟨8193, checked8193⟩, ⟨8209, checked8209⟩, ⟨8232, checked8232⟩, ⟨8245, checked8245⟩, ⟨8259, checked8259⟩, ⟨8269, checked8269⟩, ⟨8288, checked8288⟩, ⟨8302, checked8302⟩, ⟨8315, checked8315⟩, ⟨8325, checked8325⟩, ⟨8329, checked8329⟩, ⟨8345, checked8345⟩, ⟨8358, checked8358⟩, ⟨8371, checked8371⟩, ⟨8382, checked8382⟩, ⟨8398, checked8398⟩, ⟨8411, checked8411⟩, ⟨8424, checked8424⟩, ⟨8435, checked8435⟩, ⟨8445, checked8445⟩, ⟨8463, checked8463⟩, ⟨8474, checked8474⟩, ⟨8477, checked8477⟩, ⟨8490, checked8490⟩, ⟨8500, checked8500⟩, ⟨8504, checked8504⟩, ⟨8517, checked8517⟩, ⟨8527, checked8527⟩, ⟨8531, checked8531⟩, ⟨8541, checked8541⟩, ⟨8548, checked8548⟩, ⟨8552, checked8552⟩, ⟨8555, checked8555⟩, ⟨8558, checked8558⟩, ⟨8561, checked8561⟩, ⟨8577, checked8577⟩, ⟨8607, checked8607⟩, ⟨8660, checked8660⟩, ⟨8684, checked8684⟩, ⟨8731, checked8731⟩, ⟨8760, checked8760⟩, ⟨8808, checked8808⟩, ⟨8843, checked8843⟩, ⟨8893, checked8893⟩, ⟨8923, checked8923⟩, ⟨8979, checked8979⟩, ⟨9022, checked9022⟩, ⟨9071, checked9071⟩, ⟨9105, checked9105⟩, ⟨9158, checked9158⟩, ⟨9192, checked9192⟩, ⟨9225, checked9225⟩, ⟨9237, checked9237⟩, ⟨9255, checked9255⟩, ⟨9281, checked9281⟩, ⟨9320, checked9320⟩, ⟨9346, checked9346⟩, ⟨9385, checked9385⟩, ⟨9411, checked9411⟩, ⟨9450, checked9450⟩, ⟨9484, checked9484⟩, ⟨9524, checked9524⟩, ⟨9560, checked9560⟩, ⟨9606, checked9606⟩, ⟨9637, checked9637⟩, ⟨9677, checked9677⟩, ⟨9704, checked9704⟩, ⟨9717, checked9717⟩, ⟨9727, checked9727⟩, ⟨9737, checked9737⟩, ⟨9751, checked9751⟩, ⟨9774, checked9774⟩, ⟨9793, checked9793⟩, ⟨9813, checked9813⟩, ⟨9827, checked9827⟩, ⟨9851, checked9851⟩, ⟨9870, checked9870⟩, ⟨9895, checked9895⟩, ⟨9925, checked9925⟩, ⟨9952, checked9952⟩, ⟨9976, checked9976⟩, ⟨9997, checked9997⟩, ⟨10002, checked10002⟩, ⟨10015, checked10015⟩, ⟨10025, checked10025⟩, ⟨10035, checked10035⟩, ⟨10048, checked10048⟩, ⟨10058, checked10058⟩, ⟨10068, checked10068⟩, ⟨10079, checked10079⟩, ⟨10102, checked10102⟩, ⟨10112, checked10112⟩, ⟨10123, checked10123⟩, ⟨10128, checked10128⟩, ⟨10133, checked10133⟩, ⟨10143, checked10143⟩, ⟨10148, checked10148⟩]
def indices : Array Nat := #[0x17171615141413121111100f0e0e0d0c0b0b0a09080807060505040302020100, 0x272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818, 0x373736363535343433333232313130302f2f2e2e2d2d2c2c2b2b2a2a29292828, 0x46464545444443434242414140403f3f3e3e3d3d3c3c3b3b3a3a393919193838, 0x515150504f4f4e4e4d4d4c4c31314b4b4a4a49492d2d48482b2b474729292828, 0x46465555444454544242535340403f3f3e3e52523c3c3b3b3a3a393919193838, 0x515150504f4f4e4e4d4d4c4c31314b4b4a4a49492d2d48482b2b474729292828, 0x46465555444454544242535340403f3f3e3e52523c3c3b3b3a3a393919193838, 0x515150504f4f4e4e4d4d4c4c31314b4b4a4a49492d2d48482b2b474729292828, 0x46465555444454544242535340403f3f3e3e52523c3c3b3b3a3a393919193838, 0x646463636262616160605f5f5e5e5d5d5c5c5b5b5a5a59595858575700005656, 0x72726464717170706f6f6e6e6d6d6c6c6b6b6a6a696968686767666665650000, 0x8181727280807f7f7e7e7d7d7c7c7b7b7a7a7979787877777676757574747373, 0x909081818f8f8e8e8d8d8c8c8b8b8a8a89898888878786868585848483838282, 0x9e9e90909d9d9c9c9b9b9a9a9999989897979696959594949393929274749191, 0xa8a89e9ea7a7a6a6a5a5a4a48b8ba3a3a2a2a1a18787a0a085859f9f83838282, 0x9e9ea8a89d9dabab9b9baaaa999998989797a9a9959594949393929274749191, 0xa8a89e9ea7a7a6a6a5a5a4a48b8ba3a3a2a2a1a18787a0a085859f9f83838282, 0x9e9ea8a89d9dabab9b9baaaa999998989797a9a9959594949393929274749191, 0xa8a89e9ea7a7a6a6a5a5a4a48b8ba3a3a2a2a1a18787a0a085859f9f83838282, 0xbbbbbabab9b9b8b8b7b7b6b6b5b5b4b4b3b3b2b2b1b1b0b0afafaeaeadadacac, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0x909081819c9c8e8e9a9a8c8c98988a8a96968888949486869292848491918282, 0x9e9e9090a6a69c9ca4a49a9aa3a39898a1a19696a0a094949f9f929282829191, 0xa8a89e9eababa6a6aaaaa4a49898a3a3a9a9a1a19494a0a092929f9f91918282, 0x9e9ea8a8a6a6ababa4a4aaaaa3a39898a1a1a9a9a0a094949f9f929282829191, 0xa8a89e9eababa6a6aaaaa4a49898a3a3a9a9a1a19494a0a092929f9f91918282, 0x9e9ea8a8a6a6ababa4a4aaaaa3a39898a1a1a9a9a0a094949f9f929282829191, 0xcbcbcacac9c9c8c8c7c7c6c6c5c5c4c4c3c3c2c2c1c1c0c0bfbfbebebdbdbcbc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0x909081819c9c8e8e9a9a8c8c98988a8a96968888949486869292848491918282, 0x9e9e9090a6a69c9ca4a49a9aa3a39898a1a19696a0a094949f9f929282829191, 0xa8a89e9eababa6a6aaaaa4a49898a3a3a9a9a1a19494a0a092929f9f91918282, 0x9e9ea8a8a6a6ababa4a4aaaaa3a39898a1a1a9a9a0a094949f9f929282829191, 0xa8a89e9eababa6a6aaaaa4a49898a3a3a9a9a1a19494a0a092929f9f91918282, 0xdadad9d9d8d8d7d7d6d6d5d5d4d4d3d3d2d2d1d1d0d0cfcfcececdcdccccacac, 0xcbcbdadac9c9d8d8c7c7d6d6c5c5d4d4c3c3d2d2c1c1d0d0bfbfcecebdbdcccc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0x909081819c9c8e8e9a9a8c8c98988a8a96968888949486869292848491918282, 0x9e9e9090a6a69c9ca4a49a9aa3a39898a1a19696a0a094949f9f929282829191, 0xa8a89e9eababa6a6aaaaa4a49898a3a3a9a9a1a19494a0a092929f9f91918282, 0x9e9ea8a8a6a6ababa4a4aaaaa3a39898a1a1a9a9a0a094949f9f929282829191, 0xe5e5e4e4e3e3e2e2e1e1e0e0dfdfc4c4dededddddcdcc0c0dbdbbebebdbdbcbc, 0xdadae5e5d8d8e3e3d6d6e1e1d4d4dfdfd2d2deded0d0dcdccecedbdbccccbdbd, 0xcbcbdadac9c9d8d8c7c7d6d6c5c5d4d4c3c3d2d2c1c1d0d0bfbfcecebdbdcccc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0x909081819c9c8e8e9a9a8c8c98988a8a96968888949486869292848491918282, 0x9e9e9090a6a69c9ca4a49a9aa3a39898a1a19696a0a094949f9f929282829191, 0xa8a89e9eababa6a6aaaaa4a49898a3a3a9a9a1a19494a0a092929f9f91918282, 0xe9e9d9d9e8e8d7d7e7e7d5d5d4d4d3d3e6e6d1d1d0d0cfcfcececdcdccccacac, 0xe5e5e9e9e3e3e8e8e1e1e7e7dfdfd4d4dedee6e6dcdcd0d0dbdbcecebdbdcccc, 0xdadae5e5d8d8e3e3d6d6e1e1d4d4dfdfd2d2deded0d0dcdccecedbdbccccbdbd, 0xcbcbdadac9c9d8d8c7c7d6d6c5c5d4d4c3c3d2d2c1c1d0d0bfbfcecebdbdcccc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0x909081819c9c8e8e9a9a8c8c98988a8a96968888949486869292848491918282, 0x9e9e9090a6a69c9ca4a49a9aa3a39898a1a19696a0a094949f9f929282829191, 0xe5e5e4e4e3e3e2e2e1e1e0e0dfdfc4c4dededddddcdcc0c0dbdbbebebdbdbcbc, 0xe9e9e5e5e8e8e3e3e7e7e1e1d4d4dfdfe6e6deded0d0dcdccecedbdbccccbdbd, 0xe5e5e9e9e3e3e8e8e1e1e7e7dfdfd4d4dedee6e6dcdcd0d0dbdbcecebdbdcccc, 0xdadae5e5d8d8e3e3d6d6e1e1d4d4dfdfd2d2deded0d0dcdccecedbdbccccbdbd, 0xcbcbdadac9c9d8d8c7c7d6d6c5c5d4d4c3c3d2d2c1c1d0d0bfbfcecebdbdcccc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0x909081819c9c8e8e9a9a8c8c98988a8a96968888949486869292848491918282, 0xe9e9d9d9e8e8d7d7e7e7d5d5d4d4d3d3e6e6d1d1d0d0cfcfcececdcdccccacac, 0xe5e5e9e9e3e3e8e8e1e1e7e7dfdfd4d4dedee6e6dcdcd0d0dbdbcecebdbdcccc, 0xe9e9e5e5e8e8e3e3e7e7e1e1d4d4dfdfe6e6deded0d0dcdccecedbdbccccbdbd, 0xe5e5e9e9e3e3e8e8e1e1e7e7dfdfd4d4dedee6e6dcdcd0d0dbdbcecebdbdcccc, 0xdadae5e5d8d8e3e3d6d6e1e1d4d4dfdfd2d2deded0d0dcdccecedbdbccccbdbd, 0xcbcbdadac9c9d8d8c7c7d6d6c5c5d4d4c3c3d2d2c1c1d0d0bfbfcecebdbdcccc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000, 0x818172728e8e7f7f8c8c7d7d8a8a7b7b88887979868677778484757582827373, 0xe5e5e4e4e3e3e2e2e1e1e0e0dfdfc4c4dededddddcdcc0c0dbdbbebebdbdbcbc, 0xe9e9e5e5e8e8e3e3e7e7e1e1d4d4dfdfe6e6deded0d0dcdccecedbdbccccbdbd, 0xe5e5e9e9e3e3e8e8e1e1e7e7dfdfd4d4dedee6e6dcdcd0d0dbdbcecebdbdcccc, 0xe9e9e5e5e8e8e3e3e7e7e1e1d4d4dfdfe6e6deded0d0dcdccecedbdbccccbdbd, 0xe5e5e9e9e3e3e8e8e1e1e7e7dfdfd4d4dedee6e6dcdcd0d0dbdbcecebdbdcccc, 0xdadae5e5d8d8e3e3d6d6e1e1d4d4dfdfd2d2deded0d0dcdccecedbdbccccbdbd, 0xcbcbdadac9c9d8d8c7c7d6d6c5c5d4d4c3c3d2d2c1c1d0d0bfbfcecebdbdcccc, 0xbbbbcbcbb9b9c9c9b7b7c7c7b5b5c5c5b3b3c3c3b1b1c1c1afafbfbfadadbdbd, 0x6464bbbb7070b9b96e6eb7b76c6cb5b56a6ab3b36868b1b16666afaf0000adad, 0x727264647f7f70707d7d6e6e7b7b6c6c79796a6a777768687575666673730000]
def entry (i : Nat) := catalogue[unpack indices 8 i]?.getD ⟨0, by decide⟩
def agrees (i : Nat) := (entry i).id == unpack rootIds 16 i
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
theorem part0 : MalkisRefs.Segment agrees 0 100 := MalkisRefs.interval _ _ (by decide)
theorem part100 : MalkisRefs.Segment agrees 100 100 := MalkisRefs.interval _ _ (by decide)
theorem part200 : MalkisRefs.Segment agrees 200 100 := MalkisRefs.interval _ _ (by decide)
theorem part300 : MalkisRefs.Segment agrees 300 100 := MalkisRefs.interval _ _ (by decide)
theorem part400 : MalkisRefs.Segment agrees 400 100 := MalkisRefs.interval _ _ (by decide)
theorem part500 : MalkisRefs.Segment agrees 500 100 := MalkisRefs.interval _ _ (by decide)
theorem part600 : MalkisRefs.Segment agrees 600 100 := MalkisRefs.interval _ _ (by decide)
theorem part700 : MalkisRefs.Segment agrees 700 100 := MalkisRefs.interval _ _ (by decide)
theorem part800 : MalkisRefs.Segment agrees 800 100 := MalkisRefs.interval _ _ (by decide)
theorem part900 : MalkisRefs.Segment agrees 900 100 := MalkisRefs.interval _ _ (by decide)
theorem part1000 : MalkisRefs.Segment agrees 1000 100 := MalkisRefs.interval _ _ (by decide)
theorem part1100 : MalkisRefs.Segment agrees 1100 100 := MalkisRefs.interval _ _ (by decide)
theorem part1200 : MalkisRefs.Segment agrees 1200 100 := MalkisRefs.interval _ _ (by decide)
theorem part1300 : MalkisRefs.Segment agrees 1300 100 := MalkisRefs.interval _ _ (by decide)
theorem part1400 : MalkisRefs.Segment agrees 1400 100 := MalkisRefs.interval _ _ (by decide)
theorem part1500 : MalkisRefs.Segment agrees 1500 100 := MalkisRefs.interval _ _ (by decide)
theorem part1600 : MalkisRefs.Segment agrees 1600 100 := MalkisRefs.interval _ _ (by decide)
theorem part1700 : MalkisRefs.Segment agrees 1700 100 := MalkisRefs.interval _ _ (by decide)
theorem part1800 : MalkisRefs.Segment agrees 1800 100 := MalkisRefs.interval _ _ (by decide)
theorem part1900 : MalkisRefs.Segment agrees 1900 100 := MalkisRefs.interval _ _ (by decide)
theorem part2000 : MalkisRefs.Segment agrees 2000 100 := MalkisRefs.interval _ _ (by decide)
theorem part2100 : MalkisRefs.Segment agrees 2100 100 := MalkisRefs.interval _ _ (by decide)
theorem part2200 : MalkisRefs.Segment agrees 2200 100 := MalkisRefs.interval _ _ (by decide)
theorem part2300 : MalkisRefs.Segment agrees 2300 100 := MalkisRefs.interval _ _ (by decide)
theorem part2400 : MalkisRefs.Segment agrees 2400 100 := MalkisRefs.interval _ _ (by decide)
theorem part2500 : MalkisRefs.Segment agrees 2500 100 := MalkisRefs.interval _ _ (by decide)
theorem part2600 : MalkisRefs.Segment agrees 2600 100 := MalkisRefs.interval _ _ (by decide)
theorem part2700 : MalkisRefs.Segment agrees 2700 100 := MalkisRefs.interval _ _ (by decide)
theorem part2800 : MalkisRefs.Segment agrees 2800 100 := MalkisRefs.interval _ _ (by decide)
theorem part2900 : MalkisRefs.Segment agrees 2900 100 := MalkisRefs.interval _ _ (by decide)
theorem part3000 : MalkisRefs.Segment agrees 3000 100 := MalkisRefs.interval _ _ (by decide)
theorem part3100 : MalkisRefs.Segment agrees 3100 100 := MalkisRefs.interval _ _ (by decide)
theorem entriesAgree (i : Nat) (hi : i<3200) : agrees i=true := by
  by_cases h16 : i < 1600
  ·
    by_cases h8 : i < 800
    ·
      by_cases h4 : i < 400
      ·
        by_cases h2 : i < 200
        ·
          by_cases h1 : i < 100
          ·
            exact part0 i (by omega) (by omega)
          ·
            exact part100 i (by omega) (by omega)
        ·
          by_cases h3 : i < 300
          ·
            exact part200 i (by omega) (by omega)
          ·
            exact part300 i (by omega) (by omega)
      ·
        by_cases h6 : i < 600
        ·
          by_cases h5 : i < 500
          ·
            exact part400 i (by omega) (by omega)
          ·
            exact part500 i (by omega) (by omega)
        ·
          by_cases h7 : i < 700
          ·
            exact part600 i (by omega) (by omega)
          ·
            exact part700 i (by omega) (by omega)
    ·
      by_cases h12 : i < 1200
      ·
        by_cases h10 : i < 1000
        ·
          by_cases h9 : i < 900
          ·
            exact part800 i (by omega) (by omega)
          ·
            exact part900 i (by omega) (by omega)
        ·
          by_cases h11 : i < 1100
          ·
            exact part1000 i (by omega) (by omega)
          ·
            exact part1100 i (by omega) (by omega)
      ·
        by_cases h14 : i < 1400
        ·
          by_cases h13 : i < 1300
          ·
            exact part1200 i (by omega) (by omega)
          ·
            exact part1300 i (by omega) (by omega)
        ·
          by_cases h15 : i < 1500
          ·
            exact part1400 i (by omega) (by omega)
          ·
            exact part1500 i (by omega) (by omega)
  ·
    by_cases h24 : i < 2400
    ·
      by_cases h20 : i < 2000
      ·
        by_cases h18 : i < 1800
        ·
          by_cases h17 : i < 1700
          ·
            exact part1600 i (by omega) (by omega)
          ·
            exact part1700 i (by omega) (by omega)
        ·
          by_cases h19 : i < 1900
          ·
            exact part1800 i (by omega) (by omega)
          ·
            exact part1900 i (by omega) (by omega)
      ·
        by_cases h22 : i < 2200
        ·
          by_cases h21 : i < 2100
          ·
            exact part2000 i (by omega) (by omega)
          ·
            exact part2100 i (by omega) (by omega)
        ·
          by_cases h23 : i < 2300
          ·
            exact part2200 i (by omega) (by omega)
          ·
            exact part2300 i (by omega) (by omega)
    ·
      by_cases h28 : i < 2800
      ·
        by_cases h26 : i < 2600
        ·
          by_cases h25 : i < 2500
          ·
            exact part2400 i (by omega) (by omega)
          ·
            exact part2500 i (by omega) (by omega)
        ·
          by_cases h27 : i < 2700
          ·
            exact part2600 i (by omega) (by omega)
          ·
            exact part2700 i (by omega) (by omega)
      ·
        by_cases h30 : i < 3000
        ·
          by_cases h29 : i < 2900
          ·
            exact part2800 i (by omega) (by omega)
          ·
            exact part2900 i (by omega) (by omega)
        ·
          by_cases h31 : i < 3100
          ·
            exact part3000 i (by omega) (by omega)
          ·
            exact part3100 i (by omega) (by omega)
theorem covered : CoversRoot := by
  intro u d s v hu hd q hq
  have hs : stateIndex s < 16 := by
    unfold stateIndex localIndex
    cases s.2 0 <;> cases s.2 1 <;> cases s.2 2 <;> cases s.1 <;> decide
  let i := 2*(16*(10*u+d)+stateIndex s)+v.toNat
  have hv : v.toNat ≤ 1 := by cases v <;> decide
  have small : i < 3200 := by dsimp only [i]; omega
  have eq : (entry i).id = unpack rootIds 16 i := beq_iff_eq.mp (entriesAgree i small)
  have checked := (entry i).checked
  rw [eq] at checked
  simpa using MalkisFlatMeaning.term_sound checked q hq
#print axioms covered
end MalkisRootCover
