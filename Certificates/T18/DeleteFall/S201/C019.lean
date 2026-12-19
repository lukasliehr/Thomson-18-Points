import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 412838 through 412849 of forest segment 201 (3 roots,
walk cost 447). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S201.C019
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1bfe49d4702228110400f00281d9010b50454805710000000000000000000000000000000000000000000000001bfe49c4702228110400f00281d9010b504548057100000000000000000000000000000000000000000000000023fe49c4702228110400f00201dd010b50454805700000000000000000000000000000000000000000000000001bfe4954702228110400f00281dd010b5045480571015119cad59180809e8485c681ca162571191c06a9e6122cf0374954702228110400f00281dd010950454805710000000000000000000000000000000000000000000000001bfe4954702220110400f01281dd010b504548057100464b08d00c2a3c1117adc52186163848794f0035514ad5e42b4944702228110400f00281dd010b504548057100064456d188892c02f3a9cc71881601a243c703a56a2c5dd9424944702228110400f00281dd010b504548057000464b48500c2a3c1117adcc2186170048794f0635514ad5dc2b4944702220110400f01281dd010b504548057100064416c188892bc2e3a9b1038c40b1a243c703a56a2c5de9424944702220110400f01281dd010b50454805700000000000000000000000000000000000000000000000001bfe0954702228110400f00281dd010b50454805710"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d4502228118400f01281dd010d501570454807499450a228110400f15281dd012c1011710aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702228110400f01281dd010b50454805710"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S201.C019
