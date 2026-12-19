import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 321179 through 321180 of forest segment 156 (2 roots,
walk cost 362). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C095
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe4910502022108560a8aa40e9e82d505400055080000000000000000000000000000000000000000000000017fe4910502022108560a8aa40e9e02550554021420000000000000000000000000000000000000000000000001bfe491050202210856028aa40e9e82d5054100550820c0b883581e28a1a72a4ca3c52e2c160118811b5887a906461491050202210856028aa40e9e8255054100550808530a2e5312d1a0075bc306804c4286b4988f844ee097cf41d4110502022108560a8aa40e9e82d505400055080e150d8f6acd0120092b891021825b54f21a29185c78163784b4110502022108560a8aa40e9e02d505540214201ea2b462481c189a0c21d6839629710305804678dac428a9870411050202210856028aa40e9e82d50541005508005628ee0b4511bc9032568410cc53c2e101a3814e95c5be92e411050202210856028aa40e9e82d50540005508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64910502022108560a8aa40e9e02d50555023420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74910502022108560a8aa40ede82d50541005508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C095
