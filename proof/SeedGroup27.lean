import SeedItem
import FastSeedGroups

namespace MalkisSeedBank
open MalkisSeedRows
set_option exponentiation.threshold 20000
set_option maxRecDepth 70000
set_option maxHeartbeats 12000000
private theorem seed456 : SeedAt (1,4,4,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0x9836cc1a234ab1a508c9ac64c2322b19108b96c5ca2044b02208102c0802021b01087f86bfc21fddafee873f2b9f81c96ae4b0) (by decide)
private def e456 : Item := ⟨(1,4,4,false),seed456⟩
private theorem seed458 : SeedAt (1,4,5,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x98884c23661112ded96f44b38a34cb1a608caac6542324b19208b9ec5ce2048b02408106c0821fe5aff287f7abfbc1c734c59a) (union (MalkisFastSeed.packet _ 24 0xb640da732d39369bcb4dcd8d52c6a35c55ae2856412b20358f4ac78d5af2ad734ecca764d3af29d7342b4a158ce1f270f33115) (MalkisFastSeed.packet _ 3 0x5e912f4836c84))) (by decide)
private def e458 : Item := ⟨(1,4,5,false),seed458⟩
private theorem seed460 : SeedAt (1,4,6,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9ef64dd566ea936359b1a4d8566c29342c95324a9124fab27d4900ec80723ffb1ffc8f82c7c123a091ce4893641fb60fd904bc) (MalkisFastSeed.packet _ 12 0xb42e55596aac9547caa32533169989418c9f82cfc127dcb3ee4)) (by decide)
private def e460 : Item := ⟨(1,4,6,false),seed460⟩
private theorem seed462 : SeedAt (1,4,7,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9b2a4d8966c49343c95424a932407b203c9002c80123a491cec8c814640203e501f0807d403e1fdb4fed873e939f41c944e4a0) (union (MalkisFastSeed.packet _ 24 0xb7805a1d2af495585aac255252a8d94d6da6b65339699c94a44a3ad51d62896544b0a0ce4fc967e493ef59f7a4dd966ec93655) (MalkisFastSeed.packet _ 6 0x316e97925bc925cad6e5696f02))) (by decide)
private def e462 : Item := ⟨(1,4,7,false),seed462⟩
private theorem seed464 : SeedAt (1,4,8,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0x9835cc1a634a71a518c99c64c6322719118b95c5ca6044702218101c0806021701097f85bfc25fdd6fee973f1b9f85c966e4b1) (by decide)
private def e464 : Item := ⟨(1,4,8,false),seed464⟩
private theorem seed466 : SeedAt (1,4,9,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9888cc22e61132deb96f4cb39234c71a618ca9c6546324719218b9dc5ce6048702418105c0825fe56ff297f79bfbc5c738c59c) (union (MalkisFastSeed.packet _ 24 0xb6405a72ad39169bab4dc58d4ac6a15c53ae28d640ab20158f2ac7855aeaad714ecaa76453aea9d7142b2a1584e1ea70f13113) (MalkisFastSeed.packet _ 3 0x5e90af4816c82))) (by decide)
private def e466 : Item := ⟨(1,4,9,false),seed466⟩
private theorem seed468 : SeedAt (1,4,10,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9ef54dd4e6ea536339b194d84e6c25342a95314a90a4fa727d2900dc806a3ff71ffa8f81c7c0a3a051ce2893541fae0fd504ba) (MalkisFastSeed.packet _ 12 0xb42d5558eaac5547aaa315330e9985418a9f81cfc0a7dc73ee2)) (by decide)
private def e468 : Item := ⟨(1,4,10,false),seed468⟩
private theorem seed470 : SeedAt (1,4,11,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9b294d88e6c45343a95414a92a4077203a9001c800a3a451cea8c824640603e901f1807e403e5fdb8fed973ea39f45c948e4a1) (union (MalkisFastSeed.packet _ 24 0xb780da1caaf455583aac15524aa8d54d6ba6b55338e99c54a42a3ae51d66896944b1a0cd4fc8e7e453ef39f794dd8e6ec53653) (MalkisFastSeed.packet _ 6 0x316e57923bc915cacee5656f04))) (by decide)
private def e470 : Item := ⟨(1,4,11,false),seed470⟩
private theorem seed472 : SeedAt (1,4,12,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9ef44dd466ea136319b184d8466c21342895304a9024fa327d0900cc80623ff31ff88f80c7c023a011ce0893441fa60fd104b8) (MalkisFastSeed.packet _ 12 0xb42c55586aac15478aa3053306998141889f80cfc027dc33ee0)) (by decide)
private def e472 : Item := ⟨(1,4,12,false),seed472⟩
private theorem seed474 : SeedAt (1,4,13,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0x9b284d8866c41343895404a922407320389000c80023a411ce88c82c640e03eb01f3807ec03edfdbafedb73eab9f4dc94ae4a3) (union (MalkisFastSeed.packet _ 24 0xb781da1c2af415581aac055242a8d14d69a6b45338699c14a40a3aed1d6e896b44b3a0cc4fc867e413ef19f784dd866ec13651) (MalkisFastSeed.packet _ 6 0x316e17921bc905cac6e5616f05))) (by decide)
private def e474 : Item := ⟨(1,4,13,false),seed474⟩
private theorem seed476 : SeedAt (1,4,14,false) :=
  certify _ (empty _) (by decide)
private def e476 : Item := ⟨(1,4,14,false),seed476⟩
private theorem seed478 : SeedAt (1,4,15,false) :=
  certify _ (union (union (MalkisFastSeed.packet _ 24 0x8ff547fa63fd11ef58f79c7bd23de51ef18f784735239a51cd0892e4496a24b107dd83edc1f720fb507d983ec412b2095504a8) (MalkisFastSeed.packet _ 24 0x9f694fb467da13ddc9eed4f7626c0b36039b024d80a6c033600951a4a8ca546127c593e1c9f124f8527c193e047fb63fd71fec)) (union (MalkisFastSeed.packet _ 24 0xbfcedfe6eff397f9abfccdfe62d5996acab56458676c337619cb0cd58666c3315ef4af7957bc2a8a95452aa284fb567da73ed4) (MalkisFastSeed.packet _ 9 0x191acc8d5646a3088b8443c2226110b08838440))) (by decide)
private def e478 : Item := ⟨(1,4,15,false),seed478⟩
private theorem seed480 : SeedAt (1,5,0,false) :=
  certify _ (MalkisFastSeed.packet _ 12 0x969a4b4ca5a61161c8b0d458622bd915ea8af43f7b1fbd4fde8) (by decide)
private def e480 : Item := ⟨(1,5,0,false),seed480⟩
private theorem seed482 : SeedAt (1,5,1,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xaeead774ebba95dd2aee8d7742b5295a92ad485241692074904a4815240692012d5496a94b5422c79163a8b1c457f22bf515f8) (MalkisFastSeed.packet _ 12 0xb846dc22ee119708ab844dc222bbcb5de3aef25778abbc35de0)) (by decide)
private def e482 : Item := ⟨(1,5,1,false),seed482⟩
private theorem seed484 : SeedAt (1,5,2,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xae465722a8f5947aaa36a51b4a8d5946aaa2825140a62c93162989a4c4ca60893042971e4b8ea5c192e0a8d124688a2df916fa) (by decide)
private def e484 : Item := ⟨(1,5,2,false),seed484⟩
private theorem seed486 : SeedAt (1,5,3,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb63adb1cec68b6343ae525728a8f9947caa37251b8a8d6946b2a2925148a6309318298a24c50a5cb92e5a970e4b86a2bb0fdd8) (union (MalkisFastSeed.packet _ 24 0xc41161b170d87853dc29de14b70a578125c091defd6f7e77be5bdf1de8d6f4677445ba21dd0d6e8676facb7d55b9b2dcd56e10) (MalkisFastSeed.packet _ 3 0x6333719978824))) (by decide)
private def e486 : Item := ⟨(1,5,3,false),seed486⟩
private theorem seed488 : SeedAt (1,5,4,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xae46d72228f5b47a8a36ad1b428d5b46a8a282d140262cb3160989acc4c2608b3040971ecb8e25c1b2e088d12c68822dfb16f8) (by decide)
private def e488 : Item := ⟨(1,5,4,false),seed488⟩
private theorem seed490 : SeedAt (1,5,5,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb63a5b1c6c6896341ae52d72828f9b47c8a372d1b828d6b46b0a292d1482630b318098a2cc5025cbb2e58970ecb8622bb4fdda) (union (MalkisFastSeed.packet _ 24 0xc41061b130d83853cc29ce14b30a538124c090defd2f7e37be4bdf0de8d2f4637444ba20dd0d2e8636fadb7d45b9b6dcd16e12) (MalkisFastSeed.packet _ 3 0x6333319938825))) (by decide)
private def e490 : Item := ⟨(1,5,5,false),seed490⟩
private theorem seed492 : SeedAt (1,5,6,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb41e587b6c3d96115b08a583b6c1d95f44abfa55f12aa7b553ca6ded36f29b1b4d8ca64ed327295294a64a0ae4dc966e4933fc) (MalkisFastSeed.packet _ 12 0xc2025e576f2b9789cbc365cbb6e5d96b1cb47eda3f2d1ab68d4)) (by decide)
private def e492 : Item := ⟨(1,5,6,false),seed492⟩
private theorem seed494 : SeedAt (1,5,7,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb092583d6c1e95f64ac0a55f529bbb4ddca6ced367295694a74a34d51a626245312098194c0c25bf52df88d09468422dd516e8) (union (MalkisFastSeed.packet _ 24 0xc7b86179308198045c0225fc12fc257e10bea55f522f2eb7974bc5a5e1f2e60b7304b59e5a436d21968ddb46e58836c4196125) (MalkisFastSeed.packet _ 6 0x32f5991f5c8fa6419720c98f72))) (by decide)
private def e494 : Item := ⟨(1,5,7,false),seed494⟩
private theorem seed496 : SeedAt (1,5,8,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xae45d72268f5747a9a369d1b468d5746a9a281d140662c731619899cc4c660873041971dcb8e65c172e098d11c68862df716f9) (by decide)
private def e496 : Item := ⟨(1,5,8,false),seed496⟩
private theorem seed498 : SeedAt (1,5,9,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb6395b1c2c6856340ae51d72868f9747c9a371d1b868d6746b1a291d14866307318198a1cc5065cb72e59970dcb8662bb8fddc) (union (MalkisFastSeed.packet _ 24 0xc410e1b0b0d81853ac29c614ab0a518122c0905efcaf7e17be2bdf05e8caf4617442ba205d0cae8616fabb7d4db9aedcd36e14) (MalkisFastSeed.packet _ 3 0x6332b19918823))) (by decide)
private def e498 : Item := ⟨(1,5,9,false),seed498⟩
private theorem seed500 : SeedAt (1,5,10,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb41d587aec3d56113b089583aec1d55f42abf955f0aaa77553aa6ddd36ea9b174d8aa64dd326a95254a62a0ad4dc8e6e4533fa) (MalkisFastSeed.packet _ 12 0xc2015e56ef2b5789abc355cbaee5d56b1ab47dda3ead1a768d2)) (by decide)
private def e500 : Item := ⟨(1,5,10,false),seed500⟩
private theorem seed502 : SeedAt (1,5,11,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb091583cec1e55f62ac0955f4a9bb74ddaa6cdd366a95654a72a34e51a6662493121981a4c0c65bf92df98d0a468462dd916e9) (union (MalkisFastSeed.packet _ 24 0xc7b8e178b08158043c0215fc0afc297e11bea65f526f2e77972bc595e1eae6077302b59d5a42ed21568dbb46d5882ec4156123) (MalkisFastSeed.packet _ 6 0x32f5591f3c8f96418f20c58f74))) (by decide)
private def e502 : Item := ⟨(1,5,11,false),seed502⟩
private theorem seed504 : SeedAt (1,5,12,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb41c587a6c3d16111b088583a6c1d15f40abf855f02aa735538a6dcd36e29b134d88a64cd326295214a60a0ac4dc866e4133f8) (MalkisFastSeed.packet _ 12 0xc2005e566f2b17898bc345cba6e5d16b18b47cda3e2d1a368d0)) (by decide)
private def e504 : Item := ⟨(1,5,12,false),seed504⟩
private theorem seed506 : SeedAt (1,5,13,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xb090583c6c1e15f60ac0855f429bb34dd8a6ccd366295614a70a34ed1a6e624b3123981acc0ce5bfb2dfb8d0ac684e2ddb16eb) (union (MalkisFastSeed.packet _ 24 0xc7b9e178308118041c0205fc02fc2b7e13bea6df52ef2e37970bc585e1e2e6037300b59c5a426d21168d9b46c58826c4116121) (MalkisFastSeed.packet _ 6 0x32f5191f1c8f86418720c18f75))) (by decide)
private def e506 : Item := ⟨(1,5,13,false),seed506⟩
private theorem seed508 : SeedAt (1,5,14,false) :=
  certify _ (empty _) (by decide)
private def e508 : Item := ⟨(1,5,14,false),seed508⟩
private theorem seed510 : SeedAt (1,5,15,false) :=
  certify _ (union (union (MalkisFastSeed.packet _ 24 0xa6bd535e69af14c8da645d323299154c89a6445295294a54a50a0a65052a829137159b89cdc526e2537119b884cfb267d533e8) (MalkisFastSeed.packet _ 24 0xb4615a306d181682cb4155a0a2c1bb60dbb06e5836ac1b360d8abda55ecaaf61552daa95d54b2aa555529aa94535f69af74d7c)) (union (MalkisFastSeed.packet _ 24 0xca2ee516f28b9945aca2ce51631ab98d5ac6ac626b7135789acc4d5626a7135188e4c47162382f0b9785abc2c5a316d18768c4) (MalkisFastSeed.packet _ 9 0x19994ccc9666432afb957bcabe655eb2af39578))) (by decide)
private def e510 : Item := ⟨(1,5,15,false),seed510⟩
private theorem seed512 : SeedAt (1,6,0,false) :=
  certify _ (MalkisFastSeed.packet _ 12 0xad5a56acab561445ca22d5116288694432a2184b4525a252d10) (by decide)
private def e512 : Item := ⟨(1,6,0,false),seed512⟩
private theorem seed514 : SeedAt (1,6,1,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xbf495fa46fd217e85bf41dfa12fd057e81bf405c1f6e0f7707cb83d5c1e6e0f15accad6556b2288d9446aa234510f288754438) (MalkisFastSeed.packet _ 12 0xc45ae22cf116988b2c458e22c30f298792c3c85fa56fd277e94)) (by decide)
private def e514 : Item := ⟨(1,6,1,false),seed514⟩
private theorem seed516 : SeedAt (1,6,2,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xbef65f7aadf996fcab7a25bd0ade396f1ab7465ba2aba495d22ae7e573eab8f95c7aad9656caab6095b02a3c651e2a89c944e2) (by decide)
private def e516 : Item := ⟨(1,6,2,false),seed516⟩
private theorem seed518 : SeedAt (1,6,3,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc35ae1acf022b8113befa5f7cadfc96fe2b7b25bd8ade496f22b7525ba8aba695d32ae825740ab6795b3aad8656c2a88412d00) (union (MalkisFastSeed.packet _ 24 0xcadde4c3726179265c931e495724a790f5c879e3e931f458f2cc79563c231bbb8ddbc6e6e372f197b8cbbc516e28af143b8a1b) (MalkisFastSeed.packet _ 3 0x65ab32d5595bd))) (by decide)
private def e518 : Item := ⟨(1,6,3,false),seed518⟩
private theorem seed520 : SeedAt (1,6,4,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xbef6df7a2df9b6fc8b7a2dbd02de3b6f18b746dba22ba4b5d20ae7ed73e2b8fb5c78ad96d6ca2b60b5b00a3c6d1e2289cb44e0) (by decide)
private def e520 : Item := ⟨(1,6,4,false),seed520⟩
private theorem seed522 : SeedAt (1,6,5,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc35a61ac702298111befadf7c2dfcb6fe0b7b2dbd82de4b6f20b752dba82ba6b5d30ae82d7402b67b5b38ad86d6c2288452d02) (union (MalkisFastSeed.packet _ 24 0xcadce4c3326139264c930e495324a390f4c878e3e971f418f2dc79463c2b1bb98dd9c6e66372719798cb9c516628a714398a19) (MalkisFastSeed.packet _ 3 0x65ab72d5195bc))) (by decide)
private def e522 : Item := ⟨(1,6,5,false),seed522⟩
private theorem seed524 : SeedAt (1,6,6,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc1fa6019700c97fddbfee5fed6ff697f24bd9a5ec32f29b794cb9c2dce12e6bb735cb96edcb72e3197164b57e58736c3995f24) (MalkisFastSeed.packet _ 12 0xc8e26309718498ba4c5c66261713098604c242e121308bb845c)) (by decide)
private def e524 : Item := ⟨(1,6,6,false),seed524⟩
private theorem seed526 : SeedAt (1,6,7,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xbffe5fef6ff797f3cbda25ec52e72b7394b9b2dcd92e339716cb7855bc22b9d55ce8ae35571a2b5e55af0a3bd51de289a544d0) (union (MalkisFastSeed.packet _ 24 0xcc6c65793291b948cca0a64f4b27a19392c9c864753185b8c2cc5de62e53131b898cc30e6129709498465c232601f700f97ffd) (MalkisFastSeed.packet _ 6 0x3367999b5ccda66497324998da))) (by decide)
private def e526 : Item := ⟨(1,6,7,false),seed526⟩
private theorem seed528 : SeedAt (1,6,8,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xbef5df7a6df976fc9b7a1dbd06de376f19b745dba26ba475d21ae7dd73e6b8f75c79ad95d6ca6b6075b01a3c5d1e2689c744e1) (by decide)
private def e528 : Item := ⟨(1,6,8,false),seed528⟩
private theorem seed530 : SeedAt (1,6,9,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc35961ac302258110bef9df7c6dfc76fe1b7b1dbd86de476f21b751dba86ba675d31ae81d7406b6775b39ad85d6c2688492d04) (union (MalkisFastSeed.packet _ 24 0xcadc64c2b26119262c9306494b24a190f2c87863e8f1f438f2bc794e3c331bb58dd8c6e56372319758cb8c515628a314358a18) (MalkisFastSeed.packet _ 3 0x65aaf2d5395ba))) (by decide)
private def e530 : Item := ⟨(1,6,9,false),seed530⟩
private theorem seed532 : SeedAt (1,6,10,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc1f96018f00c57fdbbfed5feceff657f22bd995ec2af297794ab9c1dce0ae6b7735ab96ddcb6ae3157162b57d5872ec3955f22) (MalkisFastSeed.packet _ 12 0xc8e16308f18458ba2c5c56260f13058602c241e120b08b7845a)) (by decide)
private def e532 : Item := ⟨(1,6,10,false),seed532⟩
private theorem seed534 : SeedAt (1,6,11,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xbffd5feeeff757f3abda15ec4ae7277392b9b1dcd8ae335716ab7865bc26b9d95ce9ae36571a6b5e95af1a3be51de689a944d1) (union (MalkisFastSeed.packet _ 24 0xcc6ce578b2917948aca0964f5327a39394c9c8e474b18578c2ac5dd62e4b1317898ac30d6128f09458463c231601ef00f57ffb) (MalkisFastSeed.packet _ 6 0x3367599b3ccd96648f324598dc))) (by decide)
private def e534 : Item := ⟨(1,6,11,false),seed534⟩
private theorem seed536 : SeedAt (1,6,12,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc1f86018700c17fd9bfec5fec6ff617f20bd985ec22f2937948b9c0dce02e6b37358b96cdcb62e3117160b57c58726c3915f20) (MalkisFastSeed.packet _ 12 0xc8e06308718418ba0c5c46260713018600c240e120308b38458)) (by decide)
private def e536 : Item := ⟨(1,6,12,false),seed536⟩
private theorem seed538 : SeedAt (1,6,13,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xbffc5fee6ff717f38bda05ec42e7237390b9b0dcd82e3317168b786dbc2eb9db5cebae36d71aeb5eb5af3a3bed1dee89ab44d3) (union (MalkisFastSeed.packet _ 24 0xcc6de578329139488ca0864f5727a79395c9c9e474318538c28c5dc62e4313138988c30c6128709418461c230601e700f17ff9) (MalkisFastSeed.packet _ 6 0x3367199b1ccd866487324198dd))) (by decide)
private def e538 : Item := ⟨(1,6,13,false),seed538⟩
private theorem seed540 : SeedAt (1,6,14,false) :=
  certify _ (empty _) (by decide)
private def e540 : Item := ⟨(1,6,14,false),seed540⟩
private theorem seed542 : SeedAt (1,6,15,false) :=
  certify _ (union (union (MalkisFastSeed.packet _ 24 0xb9a55cd26e69172cdb965dcb32e59572c9b9645c552e2a57150b5765abaad5d161bdb0ddd86f2c37561b9b0dc57c52be255f10) (MalkisFastSeed.packet _ 24 0xc22561127089183e4c1f160f82ff4b7fa3bfd25fe8aff437fa0bd7e5ebeaf5f1793dbc9dde4f2f2757939bc9c5cd36e697734c)) (union (MalkisFastSeed.packet _ 24 0xcd36e69af34d99a6acd34e69a33019980acc0465c972e479724cb9165c872e4196e4cb7165b8316f98b7ac5bc611370897844c) (MalkisFastSeed.packet _ 9 0x19bdccded66f63359b9acbcd6666b2b35939ac8))) (by decide)
private def e542 : Item := ⟨(1,6,15,false),seed542⟩
private theorem seed544 : SeedAt (1,7,0,false) :=
  certify _ (MalkisFastSeed.packet _ 12 0xbe965f4aafa516e3cb71d5b8e2dc496e22b71056a92b5455aa0) (by decide)
private def e544 : Item := ⟨(1,7,0,false),seed544⟩
private theorem seed546 : SeedAt (1,7,1,false) :=
  certify _ (union (MalkisFastSeed.packet _ 24 0xc7e963f471fa18fcdc7e5e3f331f958fc9c7e4622b7115788acc455622a711517d34be995f4c2dca96e52b7285b8b2dc556e28) (MalkisFastSeed.packet _ 12 0xcb4265a0b2d0193f5c9f9e4fd327e593f1c9f863f571fa78fd4)) (by decide)
private def e546 : Item := ⟨(1,7,1,false),seed546⟩
private theorem seed548 : SeedAt (1,7,2,false) :=
  certify _ (MalkisFastSeed.packet _ 24 0xc7be63deb11098882c4226210b10698832c3ea61f4afc797e3abf125f88afba97dd2beba5f5cafab97d5ab7de5beeadcf96e7a) (by decide)
private def e548 : Item := ⟨(1,7,2,false),seed548⟩
def find27 (x : Nat) : Item := (if x < 502 then (if x < 478 then (if x < 466 then (if x < 460 then (if x < 458 then e456 else e458) else (if x < 462 then e460 else (if x < 464 then e462 else e464))) else (if x < 472 then (if x < 468 then e466 else (if x < 470 then e468 else e470)) else (if x < 474 then e472 else (if x < 476 then e474 else e476)))) else (if x < 490 then (if x < 484 then (if x < 480 then e478 else (if x < 482 then e480 else e482)) else (if x < 486 then e484 else (if x < 488 then e486 else e488))) else (if x < 496 then (if x < 492 then e490 else (if x < 494 then e492 else e494)) else (if x < 498 then e496 else (if x < 500 then e498 else e500))))) else (if x < 526 then (if x < 514 then (if x < 508 then (if x < 504 then e502 else (if x < 506 then e504 else e506)) else (if x < 510 then e508 else (if x < 512 then e510 else e512))) else (if x < 520 then (if x < 516 then e514 else (if x < 518 then e516 else e518)) else (if x < 522 then e520 else (if x < 524 then e522 else e524)))) else (if x < 538 then (if x < 532 then (if x < 528 then e526 else (if x < 530 then e528 else e530)) else (if x < 534 then e532 else (if x < 536 then e534 else e536))) else (if x < 544 then (if x < 540 then e538 else (if x < 542 then e540 else e542)) else (if x < 546 then e544 else (if x < 548 then e546 else e548))))))
end MalkisSeedBank
