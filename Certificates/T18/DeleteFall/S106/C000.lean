import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217088 through 217111 of forest segment 106 (4 roots,
walk cost 591). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S106.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "433456e6a8a07a6013910c714ec581aa3046f48a11220f25a4699450a022140500a00e0a8ca02ca000f80ac08000000000000000000000000000000000000000000000001ffe699450a022140500a00e0a8ca02ca000f80a8180000000000000000000000000000000000000000000000023fe699450a022140500a00e0a88a82ca000f80a8180000000000000000000000000000000000000000000000023fe691450a022140540200e0a8ca82ca000f80a8180000000000000000000000000000000000000000000000023fe691450a022140500a00e8a88a82ca000f80a8180000000000000000000000000000000000000000000000023fe691450a022140500a00e0a8ca82ca000f80a8180000000000000000000000000000000000000000000000023fe689450a023140500a00e0a8ca82c2c08280aa080432a20b600913b8cd4a82f4340622d821b8e57a6110abd55b6689410a023140540a00e8a88a82c2c08280aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699450a023140540a00e8a8ca82c2c08290aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699450a022140540a00e8a8ca82ca000790aa18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "5699450a022140540a00e8a8ca82ca000f80ac18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5699450a022140540a00e8a8ca82ca008790aa08"⟩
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
end Thomson18.Deletion.Images.Fall.S106.C000
