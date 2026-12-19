import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217515 through 217522 of forest segment 106 (4 roots,
walk cost 696). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S106.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe499050a021140540a00e8a8ca80550550040790000000000000000000000000000000000000000000000001bfe4894502022148500a40e8a85a829504c03155800ed0ac68809e089185728c93ad23815c203221219aa7a03d82c489050a023140540a00e8a89a825505500507800000000000000000000000000000000000000000000000023fe489050a023140540a00e8a89a825505500407800000000000000000000000000000000000000000000000023fe489050a023140540a00e0a89a825505500507800000000000000000000000000000000000000000000000023fe489050a021140540a00e8a8da82550550050380000000000000000000000000000000000000000000000001bfe0894502022148540a40e8a85a829504c0315580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74894502022148540a40e8a85a82d504c0315580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8489450a022148540a00e8a85a82d504c0311780"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8499050a023140560a40e8a8da82550550050290"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6499050a023140540a00e8a8da82550550050790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S106.C016
