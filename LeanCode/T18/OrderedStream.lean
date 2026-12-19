import T18.D5MiniPositive
import T18.OrderedTinyBank
import T18.OrderedTinyRoll
import T18.PermOfferP00
import T18.PermOfferP01
import T18.PermOfferP02

/-! Small arithmetic-only registry for disjoint ordinary C08 positions.
The data checker imports the packed operations, the existing offer values
and the reference bank. Only the proof bridge needs Mathlib. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch
open CAP CAP.Enum
set_option Elab.async false

namespace Ledger
open Tiny (Bank index)

noncomputable def mode (i : Nat) := i / 70
noncomputable def link (i : Nat) := i % 70 / 35
noncomputable def degree (i : Nat) := i % 35 / 7 + 8
noncomputable def common (i : Nat) := i % 7
noncomputable def m0 (i : Nat) := 16 - degree i + 2*link i + common i
noncomputable def m1 (i : Nat) := degree i - 2*link i - 2*common i
noncomputable def feasible (i : Nat) :=
  Nat.ble (2 * link i + 2 * common i) (degree i) &&
    (Nat.beq (link i) 0 || Nat.ble (common i) 2)

noncomputable def loD (i : Nat) :=
  if link i == 0 then 1000 + 744 * (common i - 1) else 1
noncomputable def loN (i : Nat) :=
  if link i == 0 then 273800 * common i
  else if common i == 0 then (if mode i == 0 then 1560 else 1600)
  else if common i == 1 && !(mode i == 0) then 1450 else 1370
noncomputable def hiN (i : Nat) :=
  if link i == 1 then 1744 else
  if mode i == 0 then (if common i == 0 then 920 else 1370)
  else if common i == 0 then 820 else if common i == 1 then 1250
  else if mode i == 1 then 1350 else 1370

noncomputable def fees : Nat := hex% "80000000000000000080000000000000000080000000000000000080000000000000000080000002b3487e014480000002de8d9bada780000002ea36ef3a9d80000000000000000080000000000000000080000000000000000080000000000000000080000001aafd67705280000001bf5ab5d31980000001caf7f744fa80000000000000000080000000000000000080000000000000000080000000000000000080000000933f92758b80000000a01d906f3f80000000abb7a922098000000000000000008000000000000000008000000000000000008000000000000000007fffffff7541145a8d7fffffff80dd52ea127fffffff8c7680feae8000000000000000008000000000000000008000000000000000008000000000000000007ffffffe5602ab637b7ffffffe619bbbd14e7ffffffe6d34c545d37fffffffd0866eb04880000000a92d1b15f0800000011a95822f3b80000001450828c4f38000000112d84f60f07fffffffa404b563627ffffffba2b00b25868000000000000000007fffffffffdab7ba5d80000000de944e480f8000000143a2f37c63800000015a53dbcb1e80000000b72800d45f7ffffffd344079c3668000000000000000007fffffff4a10b08cf6800000002f2f00c47280000001122631869a800000016a11be68ef8000000157b7df30317ffffffec5cac205ec8000000000000000008000000000000000007fffffff7964f9970b800000005e8349ce878000000143a1998cb0800000018c7076e28f8000000052e2b2f48d8000000000000000008000000000000000007ffffffec39af269a47fffffffa8b942a120800000008dd792d89c8000000172f5e1ca1b8000000197c47cc2e780000000000000000080000000000000000080000000000000000080000000000000000080000002b3487e014480000002de8d9bada780000002ea36ef3a9d80000000000000000080000000000000000080000000000000000080000000000000000080000001aafd67705280000001bf5ab5d31980000001caf7f744fa80000000000000000080000000000000000080000000000000000080000000000000000080000000933f92758b80000000a01d906f3f80000000abb7a922098000000000000000008000000000000000008000000000000000008000000000000000007fffffff7541145a8d7fffffff80dd52ea127fffffff8c7680feae8000000000000000008000000000000000008000000000000000008000000000000000007ffffffe5602ab637b7ffffffe619bbbd14e7ffffffe6d34c545d37fffffffdff65e9d5d80000000a92d1b15f0800000011a95822f3b80000001450828c4f38000000112d84f60f07fffffffa404b563627ffffffba2b00b2586800000000000000000800000001252e598d980000000de944e480f8000000143a2f37c63800000015a53dbcb1e80000000b72800d45f7ffffffd344079c3668000000000000000007fffffff629cf795578000000044af6c945580000001122631869b800000016a11be68ef8000000157b7df30317ffffffec5cac205ec8000000000000000008000000000000000007fffffff94f97e90d380000000770bf38fd18000000143a1998cb0800000018c7076e28f8000000052e2b2f48d8000000000000000008000000000000000007ffffffee543908d527fffffffc756058c5080000000a9687a8b4e8000000172f5e1ca1b8000000197c47cc2e78000000000000000007ffffffb7bbfb46f6b7ffffffde397f1e60a800000004b702f5ca980000002b3486cd34980000002de8d8a7f9c80000002ea36de0c8f8000000000000000008000000000000000007ffffffd18a308e3d77fffffff807b465a7680000001aafd56424880000001bf5aa4a50f80000001caf7e616ee8000000000000000008000000000000000007ffffffc4dae1fe1a47ffffffeb5865d584380000000933f81477f80000000a01d7f413880000000abb797f3ff8000000000000000008000000000000000008000000000000000007ffffffdea917456107fffffff7541032c8b7fffffff80dd41bc0c7fffffff8c766fd0a58000000000000000008000000000000000008000000000000000007ffffffd1f9c8b53dd7ffffffe56029a357a7ffffffe619baaa34a7ffffffe6d34b417cc7fffffffd0865d823880000000a92d09e7e1800000011a957101348000000145081796f08000000112d83e32ea7fffffffa404a435527ffffffba2aff9f77b8000000000000000007fffffffffdaa68c4e80000000de943d1a028000000143a2e24e5d800000015a53ca9d1a80000000b727efa6557ffffffd344068955b8000000000000000007fffffff4a109f5ee6800000002f2eef966380000001122620588f800000016a11ad3aeb8000000157b7ce022b7ffffffec5cab0d7e38000000000000000008000000000000000007fffffff7964e868fb800000005e8338a0798000000143a1885ea6800000018c7065b48b8000000052e2a1c6838000000000000000008000000000000000007ffffffec39ae13b937fffffffa8b9317311800000008dd781aa8e8000000172f5d09c138000000197c46b94db"
noncomputable def initial (k : Nat) : Int := (slot 72 fees k : Int) - 2^71

noncomputable def denom (k : Nat) : Int := 1000 * (loD k : Int)
noncomputable def leftEnd (k : Nat) : Int := (loN k : Int) - denom k
noncomputable def rightEnd (k : Nat) : Int := ((hiN k:Int) - 1000) * loD k

noncomputable def form (k : Nat) (du dv dp x y : Int) : Int :=
  dp * (denom k)^2 + 2^38 * (du * (x+y) * denom k + dv * (3*x*y - (denom k)^2))

noncomputable def passes (k : Nat) (du dv dp : Int) : Bool :=
  decide (0 ≤ form k du dv dp (leftEnd k) (leftEnd k)) &&
  decide (0 ≤ form k du dv dp (leftEnd k) (rightEnd k)) &&
  decide (0 ≤ form k du dv dp (rightEnd k) (rightEnd k))

noncomputable def label (w : Nat) := w >>> 56
noncomputable def priceWord (w : Nat) := w &&& 72057594037927935
noncomputable def cost (z : Nat) : Int := (z:Int) - 2^55

noncomputable def header (w : Nat) := label w / 703
noncomputable def first (w : Nat) : Int := ((label w % 703 / 19 : Nat):Int)-18
noncomputable def second (w : Nat) : Int := ((label w % 19 : Nat):Int)-9
noncomputable def val (w : Nat) := cost (priceWord w)

noncomputable def supports (v w : Nat) :=
  if Nat.beq v w then true else
    (Nat.blt 0 v && Nat.beq (header v) (header w)) &&
    passes (index (header w)) (first v-first w) (second v-second w) (val v-val w)

noncomputable def one (A : Bank) (i w : Nat) :=
  if Nat.beq w 0 then true else
    Nat.blt i A.size && supports (slot 76 A.data i) w

noncomputable def baseSlot (w : Nat) :=
  let k := index (header w)
  (Nat.blt k 210 && feasible k) &&
  passes k (0-first w) (0-second w) (initial k-val w)

noncomputable def eitherSlot (A : Bank) (i w : Nat) :=
  if Nat.beq i 65535 then baseSlot w else one A i w

noncomputable def validPlus (A B : Bank) (links : Nat) :=
  allBelow (fun k => eitherSlot A (slot 16 links k) (slot 76 B.data k)) B.size


end Ledger

structure Parameters where
  b : Block
  bank : Tiny.Bank
  links : Nat
  expanded : Nat

noncomputable def Passed (s : Parameters) : Prop :=
  0 < s.bank.size ∧
  Ledger.validPlus Tiny.Ordinary.bank s.bank s.links = true ∧
  Tiny.Ordinary.Xor.agrees s.bank s.expanded = true

inductive Method where
  | p0 | p1 | p2 | packed | plain | direct

noncomputable def check (s : Parameters) : Method → Nat → Bool
  | .p0 => shot s.b P00.V P00.base P00.t
  | .p1 => shot s.b P01.V P01.base P01.t
  | .p2 => shot s.b P02.V P02.base P02.t
  | .packed => Tiny.Ordinary.testUsing (Tiny.Ordinary.Roll.trial s.bank s.expanded) s.b
  | .plain => Tiny.Ordinary.testUsing (Tiny.Ordinary.Roll.plain s.bank) s.b
  | .direct => Direct.Mini.Positive.run s.b

noncomputable def ordinal : Method → Nat → Nat
  | .p0 | .p1 | .p2 => position
  | .packed | .plain => Tiny.Ordinary.ordinal
  | .direct => Direct.pos

noncomputable def chunk (w n x : Nat) := (List.range n).map (slot w x)

structure Batch where
  method : Method
  rows : List Nat

noncomputable def Checked (p : Parameters) (a : Batch) : Prop :=
  allList (check p a.method) a.rows = true

noncomputable def selected (a : Batch) := a.rows.map (ordinal a.method)
noncomputable def ids (xs : List Batch) := xs.flatMap selected

noncomputable def collapse (x : Nat) : Nat :=
  let p := x ||| (x >>> 1)
  let q := p ||| (p >>> 2)
  let r := q ||| (q >>> 4)
  r ||| (r >>> 4)

noncomputable def marked (b : Block) (ys : List Nat) :=
  let O := ones 12 b.n
  let flags := collapse (b.tags ^^^ (10 * O))
  let mask := ys.foldr (fun i w => (1 <<< (12*i)) ||| w) 0
  Nat.beq ((flags ||| mask) &&& O) O

structure Packet where
  parameters : Parameters
  batches : List Batch

noncomputable def Paid (u : Packet) := Passed u.parameters ∧ ∀ a ∈ u.batches, Checked u.parameters a
noncomputable def Full (u : Packet) := Paid u ∧ marked u.parameters.b (ids u.batches) = true
noncomputable def keys (u : Packet) := (ids u.batches).map (key u.parameters.b)

theorem includeBatch {p : Parameters} {x : Batch} {ys : List Batch}
    (h : Checked p x) (k : ∀ a ∈ ys, Checked p a) :
    ∀ a ∈ x :: ys, Checked p a :=
  fun _ hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ h) (k _)

theorem insertPacket {P : Packet → Prop} {x : Packet} {xs : List Packet}
    (h : P x) (k : ∀ a ∈ xs, P a) : ∀ a ∈ x :: xs, P a :=
  fun _ hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ h) (k _)

end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch
