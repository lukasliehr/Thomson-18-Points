import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215539 through 215539 of forest segment 105 (1 roots,
walk cost 432). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C083
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "16a19cb1731e4801211190d61d2b02a30285c26a1e3218e0c0b49d4702020140540a00e8a89aa0b40058101f800e628a0d4c50c0ac0a23c6e53440620c45a63078c2e394bcc0e49d4702020140540a00e8a89aa0b40058101d880d182081114eb629a978dc083c6129d06239315344b600d345a49d4702020140540a00e8a89aa0b00058101f8013089ca31110a7adc6605a07c0e508cc88a5c46a98b103cec1d49d4302020140540a00e8a89aa0b40058101f800276ad20208a83398f8aa0318486795c26a2074ac0a8b2f842949d4302020140540a00e8a89aa0b40058101d88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702020140540a00e8a8daa0b40058101f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C083
