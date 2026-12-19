import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 243652 through 243689 of forest segment 118 (11 roots,
walk cost 540). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C083
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe61c0302122140540a00e2a8ca82e0110a8055180c564061381e4729a95a2220b9272bc6620971821a062a1102361c0302122140540a00e2a8ca82e0110a805498149730232096889e06795a03946f0b931820c412d8a6815201a61c0302122140540a00e2a8ca8260110a905590"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "761c4302122140540a00eaa8ca82e0115e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "661c0302122140540a00eaa8ca82e0115a101788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "761c0302122140540a00eaa8ca82e0114a105788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "861c4302122148540a00eaa8ca82e01017815208761c0302122148540a00eaa8ca82e01107815418861c4302122148540a00eaa8ca82e01007815608761c0302122140540a00eaa8ca82e0110a905598"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "861c0302122148540a00eaa8ca82e01102905598861c4302122148540a00eaa8c082e01157805430861c0302122148540a00eaa8ca82e01117815018761c0302122148540a00eaa8ca82e01017815218"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C083
