import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 330687 through 331276 of forest segment 161 (30 roots,
walk cost 1020). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "17fe3198102121148520a0aa955501278003c0030180000000000000000000000000000000000000000000000023fe315810a021140420a0aa905d414550550005540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "87198302121148520a0aa95554126801b400901887198302121148520a0aa95554126801a400941887198302121148520a0aa955541268013400b01877198102121148520a0aa955541278013c003018"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87018302121148520a0aa955d4126011b400d01877058102021148520a0aa955d4126011aa01d410"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "87018302120148520a0aa955d4126011b500d018"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "87158302120148520a0aa155d4152024d001950887118302120148520a0aa155d4152024d001b50887058302120148520a0aa955d41260118110551887058302120148520a0aa955d4126010d011950877018302120148520a0aa955d4126011a500d418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨8,hex% "8711010a021148520a0aa955d4132024d001ba088711010a021148520a0aa955d4132024ea0152088711010a021148520a0aa955d4132024aa0552088711010a021148520a0aa955d4132021aa05d0088711010a021148520a0aa955d4132020aa05d2088711410a021148520a0aa955d4132020aa05c2088711010a021148520a0aa155d4172024d001ba088711010a021148520a0aa155d4172021aa05d008"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "77110102121148520a0aa955d4132024d401ac088711010a121148520a0aa955d4132024d001b8087711010a021148520a0aa955d4132024e8015a08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "87110102121148520a0aa955d4132024d001bc08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "6715810a021140520a0aa905d414d505d000554087110302121148520a0aa955d4132024d001b40877110102121148520a0aa955d4132024f0013c08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "8711c10a021140520a0aa905d416a5005544a8108791c10a021140520a0aa905d41685005544a8108791c102020140520a0aa955d41685015504a810"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 30 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S161.C023
