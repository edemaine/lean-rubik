module

public import Rubik.OddHTMDiameterOrbit
public import Rubik.OddHTMDiameterTripleData
public import Rubik.OddHTMDiameterEndgameData
import Mathlib.Tactic

/-! Check the remaining seven edge pivots after four edge cubies are solved.
The cached permutations act on the sixteen stickers of the other edges. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

open DiameterOrbit (field recordAt)
open DiameterJoint (Reply pairImage)

abbrev FrontIndex := Fin 2688

abbrev TailIndex := Fin 960

def edge (i : Fin 16) : Fin 54 := edgeIndices[i.val]

def active (i : Fin 7) : Fin 16 := activeIndices[i.val]

def lengthOf (code : Nat) : Nat := code % 32

def image (code : Nat) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field (code / 32) 4 i.val)

def frontRecord (i : FrontIndex) : Nat := recordAt frontCodes 69 i

def tailRecord (j : TailIndex) : Nat := recordAt tailCodes 69 j

def forward (s : Fin 16) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field forwardCodes[s.val] 4 i.val)

def backward (s : Fin 16) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field inverseCodes[s.val] 4 i.val)

theorem frontWidth (i : Fin 84) : DiameterTriple.levels12[i.val].length = 32 := by
  fin_cases i <;> decide +kernel

theorem tailWidth (i : Fin 30) : DiameterTail.batches[i.val].length = 32 := by
  fin_cases i <;> decide +kernel

def batchEntry {n : Nat} (batches : Vector (List DiameterTail.Entry) n)
    (width : ∀ i : Fin n, batches[i.val].length = 32) (k : Fin (32 * n)) : DiameterTail.Entry :=
  let i : Fin n := ⟨k.val / 32, by have := k.isLt; omega⟩
  getElem batches[i.val] (k.val % 32) (by rw [width i]; omega)

def frontEntry (i : FrontIndex) : DiameterTail.Entry :=
  batchEntry DiameterTriple.levels12 frontWidth i

def tailEntry (j : TailIndex) : DiameterTail.Entry :=
  batchEntry DiameterTail.batches tailWidth j

def checkEntry (record : Nat) (entry : DiameterTail.Entry) : Bool :=
  lengthOf record == entry.turnCount &&
    (List.finRange 16).all (fun i => edge (image record i) == pairImage entry (edge i))

def checkFront (i : FrontIndex) : Bool := checkEntry (frontRecord i) (frontEntry i)

def checkTail (j : TailIndex) : Bool := checkEntry (tailRecord j) (tailEntry j)

def combined (a b : Nat) (i : Fin 16) : Fin 16 :=
  image a (image b i)

def fits (i : FrontIndex) (j : TailIndex) : Bool :=
  let a := lengthOf (frontRecord i)
  decide (a + lengthOf (tailRecord j) ≤ 23) ||
    (j == difficultIndex && decide (10 < a))

structure Route where
  symmetry : Fin 16
  front : FrontIndex
  tail : TailIndex

def decodeRoute (code : Nat) : Route :=
  ⟨Fin.ofNat 16 code, Fin.ofNat 2688 (code / 16), Fin.ofNat 960 (code / (16 * 2688))⟩

/-- A four-bit image in a packed permutation of the sixteen free stickers. -/
def packedImage (code i : Nat) : Nat := (code >>> (4 * i)) % 16

def checkRoute (i : FrontIndex) (j : TailIndex) (route : Route) : Bool :=
  let a := frontRecord i / 32
  let b := tailRecord j / 32
  let c := frontRecord route.front / 32
  let d := tailRecord route.tail / 32
  let s := forwardCodes[route.symmetry.val]
  let t := inverseCodes[route.symmetry.val]
  fits route.front route.tail &&
    (List.finRange 7).all fun k =>
      let mark := (active k).val
      packedImage c (packedImage d mark) ==
        packedImage s (packedImage a (packedImage b (packedImage t mark)))

def fixedIndices : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52, 3, 5, 8, 10]

def checkDirect (i : FrontIndex) (j : TailIndex) (reply : Reply) : Bool :=
  decide (reply.turnCount ≤ 23) &&
    fixedIndices.all (fun k => reply.image k == k) &&
    (List.finRange 7).all (fun k =>
      reply.image (edge (combined (frontRecord i) (tailRecord j) (active k))) == edge (active k))

def directWords : Vector Reply 195 := #v[
  ⟨20, 0x38664c4ac32c86090cd30486⟩,
  ⟨18, 0x19132d913b4055414d1b600⟩,
  ⟨19, 0x18f3056c88601801a70a88a⟩,
  ⟨18, 0x19132d9103607509a21b4ea⟩,
  ⟨17, 0x6456e889a768ced38e02⟩,
  ⟨20, 0x31e682d91229a15020769c87⟩,
  ⟨17, 0x6456e89cb03a80a2c007⟩,
  ⟨19, 0x40aa811423860a0bdc9819ee⟩,
  ⟨18, 0xc7982b7444d394ea29e0a⟩,
  ⟨18, 0xc7982b63c6a69e002a9aa⟩,
  ⟨17, 0xc8992e881b03b607134ea⟩,
  ⟨17, 0xc8996c891a710d4d01d45⟩,
  ⟨20, 0x3a266ad9121da1500ed3b48d⟩,
  ⟨17, 0x32d88588f038e0780d42⟩,
  ⟨17, 0xc8992e880ea0b6033a82d⟩,
  ⟨18, 0xc79a0b63c703c0e02c0ed⟩,
  ⟨17, 0x32d885c0aa6c00d2a810⟩,
  ⟨18, 0xe899ab63d4d5154281e00⟩,
  ⟨20, 0x3a266ad9121da1500f05408d⟩,
  ⟨19, 0x14780150040f003dc96a1ec⟩,
  ⟨18, 0x19132d9103607508ea6886d⟩,
  ⟨17, 0xc8996c8920a10cf001d45⟩,
  ⟨18, 0xc7982b74450514ea2c0f0⟩,
  ⟨18, 0x532d8f325a723490391aa⟩,
  ⟨18, 0x532d8f326070b4303920a⟩,
  ⟨17, 0xc8996e888ed828502b602⟩,
  ⟨17, 0x744cd5ba22384f051141⟩,
  ⟨18, 0x6a0b5433b54368a2e44580⟩,
  ⟨18, 0x1aa80e038094d509287a502⟩,
  ⟨20, 0x186e8ac68611b13a98461d4d⟩,
  ⟨20, 0x18ae8a466640ee3a98a2382a⟩,
  ⟨20, 0x118ae8a4666848e53627530ee⟩,
  ⟨20, 0x2cac7a06b6c54e0918723c27⟩,
  ⟨18, 0x15038ce338a0a809ee43dc2⟩,
  ⟨18, 0xed509a33c010689ee43dc2⟩,
  ⟨19, 0xc3745634454f0922461d4d⟩,
  ⟨19, 0x16363cc34b0ef3aa2489d50⟩,
  ⟨19, 0x31e7099911360581da729da4⟩,
  ⟨18, 0x1a281c671354d13dc9219ee⟩,
  ⟨18, 0xf038944534e251dec44582⟩,
  ⟨18, 0x65c4c9034e01a887034f0⟩,
  ⟨18, 0xe8988b63c6d50cea134ed⟩,
  ⟨19, 0x1913058f536003b4e02c142⟩,
  ⟨19, 0x322822d8f380ea129a082810⟩,
  ⟨18, 0x15050a025406a3812872502⟩,
  ⟨18, 0x1aa8094369c0a3892872502⟩,
  ⟨17, 0x644ce888f0389aa68e02⟩,
  ⟨17, 0x32e2858ce338db00360a⟩,
  ⟨19, 0x1d13116c79d456a890380b0⟩,
  ⟨18, 0x207688e38280a389287a502⟩,
  ⟨18, 0xed389a23b46a381287a502⟩,
  ⟨19, 0x31e70998f3a88d3c04d3c0e4⟩,
  ⟨19, 0x31e70998f0b4f03a8503b4e4⟩,
  ⟨20, 0x31e7099d111d423a80a08cea⟩,
  ⟨18, 0x65bcc96a8aa01cb050e04⟩,
  ⟨17, 0x32e264b4a76c01029c0d⟩,
  ⟨18, 0x19132d910360750a021c0ea⟩,
  ⟨19, 0x31e70ad8f12a02381a7694e5⟩,
  ⟨20, 0x31e70ad8f12a0538d50508e4⟩,
  ⟨19, 0x31e70ad8f3a82d540703b4e4⟩,
  ⟨18, 0x65b0c92c0ed0c0ad81e07⟩,
  ⟨18, 0xc8a58f3c0a72a81038a01⟩,
  ⟨18, 0x1913258f036076c0e03a82d⟩,
  ⟨18, 0xc79a0b63c6d3b5402b4f0⟩,
  ⟨20, 0x31e60add1134e53a8ad534ea⟩,
  ⟨17, 0x55348068e023bdcb099ee⟩,
  ⟨19, 0x34e58105050a02545c9221ec⟩,
  ⟨17, 0xc8996e889a75404d29d42⟩,
  ⟨18, 0x18f3056e889a7140ed11d42⟩,
  ⟨16, 0x6a9a2510ed50a2e44582⟩,
  ⟨19, 0x31e70998f129a7680ea2aa0a⟩,
  ⟨19, 0x20d5014d01e0703dc9221ec⟩,
  ⟨16, 0x54142811aa8092672cc2⟩,
  ⟨19, 0x3a2622d91029aa01cb03c0e2⟩,
  ⟨19, 0x1d13116c89da7515a254140⟩,
  ⟨19, 0x1a65c4c9040f00c14281e01⟩,
  ⟨18, 0x207808e281c70681ee4bdc2⟩,
  ⟨18, 0x6d09da381da3389687acc0⟩,
  ⟨17, 0x32e28589aa6894d50d42⟩,
  ⟨18, 0xc8998f036078282729daa⟩,
  ⟨20, 0x2c6c7986b0a98153cea89dd0⟩,
  ⟨20, 0x186e8ac6609daf229e1244f1⟩,
  ⟨20, 0x31e682d912c150040103c141⟩,
  ⟨16, 0x3b4e269207689687acc2⟩,
  ⟨18, 0x14d508e43c14251e2e4c582⟩,
  ⟨20, 0x30664c46c0b4c169d6d8188b⟩,
  ⟨19, 0x1833262371a08090c45b60a⟩,
  ⟨18, 0xc8a1d10280701daa040e1⟩,
  ⟨20, 0x30664c46e340ca0917033607⟩,
  ⟨20, 0x30664c46c0b4c16a5b05c10a⟩,
  ⟨18, 0x65bd0b03410040ed02a01⟩,
  ⟨19, 0x1833262371a096c1645b60a⟩,
  ⟨20, 0x30664c46c0b4c16a0243410a⟩,
  ⟨19, 0x3a2622d91140f011cb03c0e2⟩,
  ⟨18, 0x1914116c89da068a026c0aa⟩,
  ⟨19, 0x30c90b4a85b9e1385ea0a88c⟩,
  ⟨20, 0x44a85b87132a086c0cd2202d⟩,
  ⟨20, 0x44a85b87132a090916d2202d⟩,
  ⟨18, 0x19132d9103607508ea80870⟩,
  ⟨18, 0xc8ad8f381a750890028ad⟩,
  ⟨16, 0x644c97440d804ea2c0ea⟩,
  ⟨18, 0x65b8c9828b02b40a80941⟩,
  ⟨18, 0xc79a0b74447681b001e07⟩,
  ⟨19, 0x155068550501503c5c90a22e⟩,
  ⟨19, 0x1d13356c79d4554027680aa⟩,
  ⟨17, 0x5406d140a13bdcb219ee⟩,
  ⟨17, 0xc8996c8860710d5029d40⟩,
  ⟨18, 0x1a768a04829a28356872cc2⟩,
  ⟨18, 0x1914056c89e0050ce33a8aa⟩,
  ⟨19, 0x31e70ad8f3a84a19e072b4ed⟩,
  ⟨19, 0x31e70ad8f136053a86701d45⟩,
  ⟨20, 0x31e70a58f029a12a810540aa⟩,
  ⟨18, 0x1aa689426a870681ee43dc2⟩,
  ⟨18, 0x71c0ed1c0e18016872cc0⟩,
  ⟨20, 0x3a2622d8f0354169c046c04d⟩,
  ⟨17, 0x644ce88da368cea01d50⟩,
  ⟨17, 0x644cc7a8ad3a8072b40a⟩,
  ⟨18, 0xc8a18f540b0034a780ce4⟩,
  ⟨20, 0x31e70998f380ed81545514e4⟩,
  ⟨19, 0x31e7099d13a82d5344d3c0e4⟩,
  ⟨19, 0x31e7099d12354d3a8503b4e4⟩,
  ⟨18, 0x20369c471c1501bdc9099ee⟩,
  ⟨17, 0x744cd5ba2269da7229a7⟩,
  ⟨19, 0x1d13356c895aa129a5801a3⟩,
  ⟨18, 0x65b8c90400d0355001da1⟩,
  ⟨19, 0x22342d837ada86c0c433607⟩,
  ⟨20, 0x44685b06f310eb6c0c433607⟩,
  ⟨20, 0x44685b0710c0e92352122e0b⟩,
  ⟨19, 0x32286a591534e11a8072c0a7⟩,
  ⟨20, 0x44685b0710c0cd0994122e0b⟩,
  ⟨18, 0xc8a58f01c0a02a0703541⟩,
  ⟨19, 0x22342d837ada90916433607⟩,
  ⟨19, 0x31e682d91115503b4b029daa⟩,
  ⟨20, 0x44685b0710c0e92350d81a0b⟩,
  ⟨20, 0x30a64bc6c3ada96c17022430⟩,
  ⟨20, 0x30a64bc6c3ada8090d022430⟩,
  ⟨20, 0x3c685b0b132c866c0cd33606⟩,
  ⟨18, 0x20a01c0a68da23bd898222e⟩,
  ⟨19, 0x4067809a36a9a353d89819ee⟩,
  ⟨20, 0x3a266ad8f01e01540253a86a⟩,
  ⟨19, 0x3a266ad9100d4d3c00d01e0a⟩,
  ⟨16, 0x81e0239150389ec4c582⟩,
  ⟨18, 0x19132d913c0053c15019d40⟩,
  ⟨20, 0x31e682d9109da1502076a827⟩,
  ⟨17, 0x6456e889a338cea03607⟩,
  ⟨17, 0x32d88588e369d406c06d⟩,
  ⟨19, 0x18f3416e89d4581c435402d⟩,
  ⟨20, 0x186e8ac6609daf229c7530f1⟩,
  ⟨20, 0x2c6c7986b0a9815382461dd0⟩,
  ⟨18, 0x18f3856c78e0a81c67501a4⟩,
  ⟨19, 0x32280ad8f1c0e33b4703c067⟩,
  ⟨19, 0x322882dd109e0711ca781c90⟩,
  ⟨18, 0x532d8f326072342d38607⟩,
  ⟨19, 0x180369d82299a1698300a606⟩,
  ⟨20, 0x3a266ad910354d01ca781da1⟩,
  ⟨20, 0x31e60adcf38150514ea809a4⟩,
  ⟨20, 0x206e8aca66448c3a98a61d4c⟩,
  ⟨19, 0x3a266ad91040f001caa6a9a2⟩,
  ⟨20, 0x2a04c7ac066442c091876048c⟩,
  ⟨19, 0x31e70ad8f1a84d3a80750e03⟩,
  ⟨19, 0x31e60ad912aa0a29c0d3b4e3⟩,
  ⟨19, 0x31e72198f0b5501c150384ea⟩,
  ⟨20, 0x186e8ac6609d8a0b201244f1⟩,
  ⟨20, 0x18ae8a466640ef0922a2382a⟩,
  ⟨20, 0x118ae8a4666848f232075448f⟩,
  ⟨20, 0x2cac7a06b6c54f3aa2723c27⟩,
  ⟨18, 0xd19daa19da13822e4c580⟩,
  ⟨18, 0x20768da3688f03892872502⟩,
  ⟨18, 0x15038a0353410689ee4bdc2⟩,
  ⟨18, 0xed50d43509a7689ee4bdc2⟩,
  ⟨18, 0x1aa29caa80a033c5c96a1ec⟩,
  ⟨19, 0x322882591540e03954223407⟩,
  ⟨19, 0x344768e0282a02545c9699ee⟩,
  ⟨19, 0x18f3056e89d453b4436a887⟩,
  ⟨17, 0xc8996c885aa10ced29d40⟩,
  ⟨18, 0x20a809a469e02835267acc2⟩,
  ⟨19, 0x31e682d91040e250e0338943⟩,
  ⟨19, 0x1a65b0c90354d01daa12a02⟩,
  ⟨19, 0x18f3416e8aa0a0282582a00⟩,
  ⟨19, 0xc3745634454e3a98461d4d⟩,
  ⟨19, 0x16363cc34b0ee0918489d50⟩,
  ⟨19, 0x32286ad8f21da719c0769c2d⟩,
  ⟨19, 0x191585d13b600541402b4e2⟩,
  ⟨18, 0xc79a0b7444a801b0040ed⟩,
  ⟨19, 0x18f3056e89e07040256a9a0⟩,
  ⟨20, 0x31e60add1134e03b6072c0f0⟩,
  ⟨19, 0x160d5155029da72bdc90a22e⟩,
  ⟨19, 0x31e722d8f234f01354d384ea⟩,
  ⟨19, 0x15476954d2b4ed2bdc98222e⟩,
  ⟨19, 0x34b0511a2386070bdc9699ee⟩,
  ⟨18, 0xe89889744ed381a7810e1⟩,
  ⟨18, 0xe8988b7440468607685a4⟩,
  ⟨19, 0x1d13116e889a169e0750601⟩,
  ⟨20, 0x3a2622d9101e0701cad534e1⟩,
  ⟨18, 0xe8988b63c6d515b0029aa⟩
]

def directStart : Nat := 1 + 16 * 2688 * 960

def directWord (code : Nat) : Reply :=
  directWords[(Fin.ofNat 195 (code - directStart)).val]

/-- A positive route field either reorients the position or selects a direct word.
Zero uses a solution already present in the two endgame tables. -/
def checkCase (i : FrontIndex) (j : TailIndex) (code : Nat) : Bool :=
  if code = 0 then fits i j
  else if code < directStart then checkRoute i j (decodeRoute (code - 1))
  else checkDirect i j (directWord code)

def expensiveTails (frontLength : Nat) : List TailIndex :=
  if frontLength ≤ 7 then []
  else if frontLength ≤ 9 then tails16
  else if frontLength = 10 then tails14
  else if frontLength = 11 then tails13
  else tails12

def checkRow (i : FrontIndex) (row : Nat) : Bool :=
  (expensiveTails (lengthOf (frontRecord i))).zipIdx.all fun (j, k) =>
    checkCase i j (field row 26 k)

end Rubik.Cube.Odd.HTM.DiameterEndgame
