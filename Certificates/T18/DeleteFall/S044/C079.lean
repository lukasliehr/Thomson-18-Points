import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90964 through 90981 of forest segment 44 (10 roots,
walk cost 1095). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C079
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1ffe7198112020108520a40a85515526a012f00a410000000000000000000000000000000000000000000000001ffe7198112020108520a40a85515526a012e00a418000000000000000000000000000000000000000000000001ffe7198112020108520a40a85515526a002f00a4180000000000000000000000000000000000000000000000013fe3198112020108520a40a85545527a0107002e080000000000000000000000000000000000000000000000013fe3198112020108520a40a8554552780107002e18049040f14382f328a36ac8c6390a1804682da7284914bc14c253198112020108520a40a85545526a012f00a4100000000000000000000000000000000000000000000000017fe3198112020108520a40a85545526a012e00a418000000000000000000000000000000000000000000000001bfe3198112020108520a40a85545526a002f00a418000000000000000000000000000000000000000000000001bfe3198112020108520a40a855455268012e00b418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198112020108520a40a85555526a012f00a418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87198112020108520a40a855555268010f00bc1887198112020108520a40a855555268011f00b818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77198112020108520a40a855555268012f00b418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "87198112020108520a40a855555278012f003418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "17198112020108520a40a855555270012f007418"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "87198112020108520a40a85555527a0107002e18"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "77198112020108520a40a85555527a010f002c18"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "67198112020108520a40a8555552780107003e1887198112020108520a40a8555552780117003a18"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C079
