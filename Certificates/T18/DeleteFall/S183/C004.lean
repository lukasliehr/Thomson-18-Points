import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 376395 through 376481 of forest segment 183 (15 roots,
walk cost 779). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S183.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1a8131440046649df172e05204a38b84d3c0c80312f52c70c0f6954202028140400e01f951d1001b817011a820000000000000000000000000000000000000000000000001bfe6954202028140400e01f951d1001b817001a820000000000000000000000000000000000000000000000001bfe6954202028140400e01f951d1000f817011a82000b60a0e699e189543221273b52c5be050880a30c8e446aec556954202028140400e01f941d1001b817011a8201eb220c21a4102a98e89da11a224096065384d3bd6c027f15716954202028140400e01f941d1001b817001a8200866291183dab394230244e62d404bd0e134f03448128da406f6954202028140400e01f941d10017817011a82014822da2004653a5d07b22609065689d1340e043d2c52d9453c6954202028140400e01f941d10013817011a8201a81b14111807239317ae05204668b84d2c10a01deb625660436954202028140400e01f941d1000f817011a8201871ad2100886435f172a05204a3345c269e08025ea62e6a1966954202028140400e01f941d10007817011a820000000000000000000000000000000000000000000000001bfe695410a028140400e01f951c14054811510a820000000000000000000000000000000000000000000000001bfe695410a028140400e01f951c10055819500a820"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695410a028140400e01f951c14055819514a820"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "8695410a029140400a01f951c140d6800b94a8207695410a028140400601f951c140d5811594a8207695410a028140400e01f951d04055819510aa207695410a028140400e01f951c04055819514aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "8695430a029140400a01f951d04096800b90aa208695430a029140400a01f951c04096800b94aa208695430a029140400a01f951c14096800b94a82086954302028140400a01f951d540968154100b9076954302028140400a01f951d540168174100b9086954202028140400e01f951d14017817411a8207695410a029140400a01f951d040d6800b90aa20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76954202028140400e01f951d1401f817011a820"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695430a028140400a01f951c0409e800b94aa207695430a028140400601f951d0409d801590aa20"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S183.C004
