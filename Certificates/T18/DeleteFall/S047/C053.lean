import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 97922 through 97929 of forest segment 47 (5 roots,
walk cost 611). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S047.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe5118112120108520a40a855c0527404aa211d100c30a62f6a187588a072890681835a4e272911286067902f4745118112120108520a40a85588527404aa2115100000000000000000000000000000000000000000000000017fe5118112120108520a40a85548527404aa21151010d7988119d2e5457011580311e8804a74c54e135636008ec7b5118112020108520a40a855c0527c04aa211d001e4115ab8a9c83a4238180c58e296818a320e27408f285798805118112020108520a40a85588527c04aa211d0016221daf8a1892a8238180e58d806a626429c23bc902872b0805118112020108520a40a85548527c04aa211d000000000000000000000000000000000000000000000000023fe5118112020108520a408855c0527c04aa211d0018a708c32adb13c10f205204188f4c550094ed58d8e100f9cd75118110020108520a40a85588527c04aa211d00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "85118112120108520a40a855c8527e04aa210d1085118112120108520a40a855c8527004aa217d10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118112120108520a40a855c8527c04aa211d10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "65118112120108520a40a855c8527404aa215d10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75118112120108520a40a855c8122a04aaa5ad10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S047.C053
