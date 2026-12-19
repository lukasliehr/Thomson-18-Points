import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 412787 through 412813 of forest segment 201 (9 roots,
walk cost 1286). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S201.C013
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1811a1d069a225814429d2f4b00d5c4e50b84a191e881bfb084499410a228110400f15281d90115401aa0117001a7015ea7220388961610c93a5ab88cac02a017090623d0a458499410a228110400f15201dd0115401aa0117001e4119ab722238014149cac49e2b681851a84e0c10f21be3cc9499410a228110400f14281d90115401aa01170014901d8e595a488de28050638cac4b571805c0520c413fb5d51499410a228110400f14201dd0115401aa0117000000000000000000000000000000000000000000000000023fe499410a228110400f14201dc0115401aa0117000000000000000000000000000000000000000000000000023fe499410a228110400f14201d90115401aa0117000000000000000000000000000000000000000000000000023fe499410a228110000f14201dd0115401aa0117000000000000000000000000000000000000000000000000023fe489410a228110400f14201d90115405aa0117000000000000000000000000000000000000000000000000023fe41d430a128010000f15281dd01155001f0118080c51a50f385a06122a58a0e2858049c6473571819e2520bbc3c099410a228110400f15281dd0115401aa011700151785805b4ae2406849c46819e8535711904049ca17317855b099410a228110400f15281dc0115401aa011700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4302128110400f15281dd01155010f015408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d430a128110400f15281dd01155001f011808"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4302128110400f15281dd01155011f015008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "149d430a128110400f01281dd01155011f045480"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8499010a229118420f15281dd0115405aa055000849d4302128118400f01281dd011550157045480749d4302128110400f11281dd01155015f005480"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7499410a228110400f15281dd0115405aa011708"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8499050a229110400f15281dd012d40550010f10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S201.C013
