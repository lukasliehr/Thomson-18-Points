import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 198507 through 198517 of forest segment 96 (7 roots,
walk cost 1161). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C089
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe69dc502020108500840e8a9007c2a81aa005580000000000000000000000000000000000000000000000001bfe69dc502020108500840e8a9005c2a81aa005580171018ec2b48e1bc5052121810c853223089ae5a4e503ff005f69dc502020108500840a8a9007c2a81aa00558000f599a129c8e1c4504292c31208681e208d4e5a4e5647f005f69dc502020108400840e8a9007c2a81aa005580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699c50a021100520840e8a9007d2a858280aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769dc50a021100500800e8a9007d2a80aa0187888699c50a021100520800e8a9007d2a858380aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769dc50a021100500800e8a9007d2a81aa010788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869dc502020108500800e8a9007d2a81aa015780669dc50a020100500800e8a9007d2a81aa011788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769dc502020108500840e8a9007d2a81aa015580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S096.C089
