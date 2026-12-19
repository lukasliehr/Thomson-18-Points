import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90858 through 90861 of forest segment 44 (4 roots,
walk cost 1239). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C065
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe7198112120108520a40a85514126e002aa10d000000000000000000000000000000000000000000000000017fe7198112120108520a40885514127c002aa11d000000000000000000000000000000000000000000000000023fe7198112120108520a40885514126e002aa10d000000000000000000000000000000000000000000000000023fe7198112100108520a40885514127c002aa11d000000000000000000000000000000000000000000000000023fe7198112100108520840a85514127c002aa11d00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67198112120108520a40a855541278002aa13d10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87198112120108520a40a855541270002aa17d10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77198112120108520a40a85554127e002aa10d10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "67198112120108520a40a85554127c002aa11d10"⟩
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
end Thomson18.Deletion.Images.Fall.S044.C065
