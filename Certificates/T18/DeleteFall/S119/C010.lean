import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 243960 through 243970 of forest segment 119 (6 roots,
walk cost 1066). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "23fe499410a023140540a00e2a88a834011a8000e880000000000000000000000000000000000000000000000023fe499410a023140540200e2a88a834011a8000f880000000000000000000000000000000000000000000000023fe499410a023140540200e2a88a830211a8000f880cc44465090eb829e9689c071ca11c10623d31629a25830c9484990102022148540a40e2a88a830211aa0555001ca64008389a3891e5499613b8b14bc301b1622190a0349cd0f4990102022148540a40e2a88a830211aa0554801a75bc0950dc28860641584395c9885eb60e041014833798c784990102020148540a40eaa88a834211aa0455801a74bc0b51606885c260d043a5c588d8b78608500443368d11f4990102020148540a40eaa88a834211aa0454800000000000000000000000000000000000000000000000023fe4990102020148540a40caa88a834211aa045580000000000000000000000000000000000000000000000001ffe4990102020148540a406aa88a834211aa0455800000000000000000000000000000000000000000000000023fe491410a023140540200eaa88a834211a800078816538daf838ca124080b09102d8a68a28311e9805c71949a1ce491410a023140540200eaa88a834011a8000f8800971deb228b1340281b44c419af1018a811c74ac612c79391b4910102022148540a40eaa88a814211aa055500164334507a5c38818151ca83b169716235004f0c10d21bae0b74910102022148540a40eaa88a814211aa0554800000000000000000000000000000000000000000000000023fe4910102022140540a40eaa88a834211aa05548008e30a0c3b47103c29428ab434d05300220d6f0c52e29f479024910102020148540a40eaa88a834211aa055500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7499410a123140540a00eaa88a834215a8010f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "4499410a023140540a00eaa88a834215a8010f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "84990102023148560a40eaa88a834215aa0554007499410a123140560a00eaa88a834215a8010b80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64990102022148540a40eaa88a834215aa055580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "74994102022148540a00eaa88a834215aa015780"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C010
