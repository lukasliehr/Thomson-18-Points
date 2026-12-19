import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101507 through 101512 of forest segment 49 (3 roots,
walk cost 436). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C115
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe5958112021100520a40a854155340545400aa800000000000000000000000000000000000000000000000023fe59581120211005208c0a854155260545400aa800000000000000000000000000000000000000000000000023fe5158112021100520ac0a854155320155400aa800000000000000000000000000000000000000000000000023fe51581120211005208c0a854155260555400aa801002a5e483567618615385102da251d23745067b0a1243258904958112021100520a40a854155360555400aa800660a9c4830e0409657b53102c6d128ae09d30232267a1661af4958112021100520a40a854155360545400aa800670a9e4831c0408c56ad3102da91a84e09e05232267a14edaf4958112021100520a40a854155340555400aa801ab0986983d8e01d4820a250ad488a605610ce00da279c561c14858112021100520a40a854155360555400aa8010a2a584839670184178db102c6a0b530745067b04521d5c19f4158112021100520a40a854155360555400aa800000000000000000000000000000000000000000000000023fe4158112021100520a40a854155360455400aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "75118312121108520ac0a85415536054d401a40845958112021100520ac0a854155360555401aa80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65118112121108520ac0a85415536054d401ac08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C115
