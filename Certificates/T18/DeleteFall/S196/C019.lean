import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 402741 through 402963 of forest segment 196 (12 roots,
walk cost 1571). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C019
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe4910502128148420e0528a94612d4055504d020000000000000000000000000000000000000000000000001bfe4910502128108520e0528a94612d4055504d0201862412f088e3729ab044a8139872c486681300bd0a58c3e0314910502128108520e0528a94612d4045504d020169890c041c4d1b150715e17902341a2582d4d138e90302fc804110502128148420e0528a94612d4055504d020148890c03b44c1ad30715e179023520d12c16d138e9030320804110502128108520e0528a94612d4055504d020"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702128148500e0528a95010ab84d00090a8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702128148500e0528a95210a184d0205510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74910502128148520e0528a94612d4055504f020"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74910502128148520e0528a95612d4055504d020"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "74954502028140520e0528a95610d5815504d0208495450a028140500e0528a94e1055819514e020"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "74954702128140500e0528a94410a584f0a05510"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "84954702128140500e0528a94410af84d000b0a8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "74954702128140500e0528a95610a584d0205510"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "7489450a029148520e8528a81a114055aa04c02884954702128148500e0528a94410ab84d000b0a874954702128140500e0528a95610a504d0205710"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C019
