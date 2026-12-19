import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 248277 through 248312 of forest segment 121 (15 roots,
walk cost 1227). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S121.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "c913ca0185477222c6ae04285c719049819116816f5332e44a49d421a023140540a00e208da0015c02510aa40229708f07b14d2a0232180b8b16f42809819a238c8e287ffd2b49d4212023140500a00e2a8da00168124100b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "849d431a022140540a00ea08da0015c13510aa40849d431a022140540a00eaa8da0015c134100518749d431a022140540a00eaa8da0005c135102818749d431a023140540a00ea08da0015c12510aa40"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d431a022140540a00eaa8da00148135100b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "849d431a022140540a00eaa8da0017c124111408849d431a022140540a00eaa8da0017c024113408849d4312022140560a00eaa8da00948155000b90849d4212022140560a00ea28da0095c15501a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "749d431a023140540a00eaa8da0007c124102818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d431a023140540a00eaa8da00168124100b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "849d431a023140540a00eaa8da00160124100f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d421a022140540a00ea28da0017c13411a840"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "749d431a022140540a00eaa8da0007c134102818"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "849d431a022140540a00ea08da0017c13410aa40"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S121.C008
