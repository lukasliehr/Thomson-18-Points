import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 248223 through 248274 of forest segment 121 (14 roots,
walk cost 368). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S121.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "749d411a022140540a00eaa8da00de000e100788849d411a022140540a00eaa8da00dc000f801c18849d411a022140540a00eaa8da00de000f800c18849d411a022140540a00eaa8da00dc000b801d18749d411a022140540a00eaa8da00de000b800d18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "849d431a022140540a00eaa8da00150136100788849d431a023140540a00eaa8da00150126100788849d431a022140540a00eaa8da00150027913408849d4312022140560a00eaa8da00150123915500849d431a022140540a00eaa8da00150023913508849d411a022140540a00eaa8da00dc001e100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "749d421a023140540a00ea28da0015c12511a840849d431a023140540a00eaa8da0015c025112408749d431a022140540a00eaa8da00950116100788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S121.C006
