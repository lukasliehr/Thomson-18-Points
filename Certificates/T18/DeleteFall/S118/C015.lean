import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 241799 through 241843 of forest segment 118 (16 roots,
walk cost 1061). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "13fe49d4302020140540a00eaa8d880be0054200f801ec7105052167885a030ca93b22f2c12b029030b84d3131386249d4302020140540a00eaa8d880ae0054200f801c4115917b5491a0070acd0601715344941881740ef195c6c2949d4302020140540a00e8a8d880be0054200f800000000000000000000000000000000000000000000000023fe49d4302020140540a00e8a8d8803e0054200f800e11962f340480248c5356e6a980110233222b715e981dd984649d4302020140540a00e2a8d880be0054200f8006c72ca0110e86a62a79a012846f3c1c4321226aa2b0303358b49d4302020140540a00e2a8d880ae0054200f801a6115f1638e80a40a1ac90601aa8ac44321307046f397a14d249d4302000140540a00e8a8d880be0054200f800b070564030cd3c50a789233406f429a4094e98b00272e4ac2549d4202020140540a00ea089aa0bc01a8401f80181289f16c0eb328092206e629a05c5062092778c2e816cc8314954302020140540a00eaa8d880be0054200f800000000000000000000000000000000000000000000000023fe4954302020140540a00eaa8d880ae0054200f8008b4b0e008ca853a0d79a220946623a077a1a24c5405b20518609d4302020140540a00e8a8d880be0054200f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "749d4302020140540a00eaa8daa03e0160100f90749d4302020140540a00eaa8daa03c0160101f90749d4302020140540a00eaa8daa03d0160101790749d430a020140540a00eaa8daa09d0007801618749d430a020140540200eaa8da209f0007901528"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "749d4202020140540a00ea28daa0b501a8405790749d4202020140540a00ea28daa0b541a8405590"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "749d4202020140540a00ea28daa0be01a8400f90749d4202020140540a00ea28daa0bc01a8401f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "749d4302020140540a00eaa8d8a0bc0054201f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "649d4302020140540a00eaa8d8a0be0054200f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "749d4302020140540a00eaa8da80bd0205201790849d4302020140540a00eaa8da80b50205205790"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d4302020140540a00eaa8da80bc0205201f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "849d4302020140540a00ea08daa0b540aa405590849d4302020140540a00eaa8da80be0205200f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C015
