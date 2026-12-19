import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 289943 through 289978 of forest segment 141 (13 roots,
walk cost 1133). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "13fe495c10a022150540200dba034808a102d000b880417a8e080dc5491ab4199102de92848e38da2419518301699d495411a022150540200dba034808a102d000b880000000000000000000000000000000000000000000000023fe495411a022150540200db2034808a102d000b880000000000000000000000000000000000000000000000023fe495411a020150540a00dba034808a1029200b880000000000000000000000000000000000000000000000023fe415c11a023150540a00d1282500d014a84007a00000000000000000000000000000000000000000000000023fe415c11a023150540a00d1282480d014a8400ba0000000000000000000000000000000000000000000000001bfe415c11a023150140a00d1282580d014a8400fa0141190d07ad2568182438f1031623955148c2d439e481bdc4e4415c11a023150140a00d1282580d014a8400f800000000000000000000000000000000000000000000000023fe415c11a023150140a00d1282500d014a8400fa00000000000000000000000000000000000000000000000023fe415c11a023150140a00d1282480d014a8400ba00000000000000000000000000000000000000000000000023fe415c11a023150140200d1282580d014a8400f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5495c11a022150540a00d92835808a14a8400fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8495c11a022150540a00dba834808a102b8025287495c11a022150540a00d3a035808a124a400fa07495c11a022150540a00d3a034808a124a402fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c11a022150540a00dba834808a102d200b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "8495c11a023150540a00d92825c0d014a84007a08495c11a022150540a00dba835808a100b800d288495c11a022150540a00dba834808a102c200f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c11a023150540a00d9282580d014a8400fa0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8495c11a023150540a00d92825a0d014a8400ba08495c11a023150540a00d9282480d014a8402fa0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "8495c11a023150540a00d3802580d0126a400fa07495c11a023150540a00d92824a0d014a8402ba0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C012
