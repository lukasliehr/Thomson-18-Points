import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215734 through 215781 of forest segment 105 (11 roots,
walk cost 706). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C123
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "186585f16a8a9220071b850601a25c5ea4189049c6171400014499470a120148540a00e8a88a8009468520159002438e262b80f1412b4314d6990a0088128dec5c1c78a770c7a499470a120148540a00e8a88a800946842015900cc3c461289a9729eb41200704a74c08640df1589aa60370c7a499470a120148500a00e8a88a80094685201590070028c46056713931435e52402612d2e28d0d0322753caa577499470a120148500a00e8a88a8009468120159008d01943608a90bcf1441cb208c182c0d40cae4c58a3bcaa577099470a120148540a00e8a88a80094684201590"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "749d470a120148540a00e8a880808bc685245420749d4702120148540a00e8a89a000bc152129520749d4702120148540a00e8a89a800bc152128520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d470a120148540a00e8a88a80894685201590"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "849d4702120148540a00e8a89a00abc205029428849d4702120148540a00e8a88a80aac102968520749d470a120148540a00e8a89a80894285201590849d470a120148540a00e8a89a008bc285009428749d470a120148540a00e8a89a008bc285201428"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "749d4702120148540a00e8a88080abc685245420849d4702120148540a00e8a88a80abc285248028"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C123
