import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 210998 through 211018 of forest segment 103 (5 roots,
walk cost 1022). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe6998502020140560a40a0a80aa2c0415500aa901891a1ae23cf032c202a8510214c6c4c2839271ade12923548a299c502020140560a40a8a80aa2c0415500aa9010a30dcb2300f140a70b5310190d129900c48f2adc71a6a89a6299c102020140560a40a8a80aa2c0415500aa901245344870e20805857996749c6b7142f8b0022414d3218ec4a291c50a021140560a40e8a84aa24040aa1002980697a16e234ec300302a851011ec521a2839271ae2129916dac291c502020140560a40a8a80aa2c0415500aa900000000000000000000000000000000000000000000000023fe099c502020140560a40a8a80aa2c0415500aa90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76998502020140560a40e8a84aa2c0455500aa90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "66998502020140560a40e8a84aa2c1455500aa10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699c502020140560a40e8a84aa2c0415500aa90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5699c502020140560a40e8a84aa2c1415500aa10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7699c50a021140560a40e8a84aa2c040aa100298"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C002
