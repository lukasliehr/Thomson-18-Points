import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 86017 through 86061 of forest segment 42 (20 roots,
walk cost 614). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S042.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe5958512020100500840a8550553700c5501aa800000000000000000000000000000000000000000000000023fe5958412020100500840a8550553700c5501aa800000000000000000000000000000000000000000000000017fe5158712120108400a40a8550553700c81045508000000000000000000000000000000000000000000000001bfe5150712120108400a40a8554553700c810455080000000000000000000000000000000000000000000000023fe5150712120108400a40a8550553700c81045508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "85118512120108500a40a855455370095505e8088511c512120108500a40a855455370095505e8008511c512020108500a40a855455370095505ea008591c512020108500a40a855455370095505aa008595c512020108500a40a855455370095501aa008591c512020100500a40a855455370095505aa808595c512020100500a40a855455370095501aa80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65958512020100500a40a8554553700d5501aa80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "85158712120108500a40a8554553700d8504540885158712120108500a40a855455370098104d50885158712120108500a40a855455370098504d40885918512020108500a40a8554553700d5505aa0085958512020108500a40a8554553700d5501aa00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75158712120108500a40a8554553700d81045508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨6,hex% "85158712120108520a40a855455370045505810885118512120108500a40a8554553700da904550885118512120108500a40a85545537009a904d50885118512120108500a40a85545537009ad04d40885118512120108500a40a855455370091d04f80885118712120108500a40a85545537009a104d508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 20 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S042.C000
