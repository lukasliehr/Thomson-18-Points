import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 201240 through 201240 of forest segment 98 (1 roots,
walk cost 345). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S098.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1a033d2e8a163610e512830581cc89d226a8af219030c2b08114994502120108540800e8a9007b6a05a800578012d5882819d46815ec7122009ca3811e98b1483096e6839bc854994502120108540800e8a9007b2a05a80057800000000000000000000000000000000000000000000000017fe4994502120108540800e8a900796a05a800578008f119a50b0111b9698214740e066a8a12080e644ef5a5b54524994502120108140800e8a9007b6a05a80057801c32c12f3c4ca689805848853991394686816978606113588074994102122108540800e8a9007b6a05a8005780051611430242f3c10b719a5819030bc8d514e2039914af1c0564994102122108540800e8a9007b6805a80057800311a1e71180e240ab6a989819a8184820398a29deb8a75b8334994102120108540800e8a9007b6a05a80057800c34316d715e43a829040510092b639a623cf15220128c6c0064914502122108540800e8a9007b6a05a8005780010598e12898823c714b54e240c0125e11a1ae59caa646b106b4914502122108540800e8a9007b6a05a80053801630c1f16a989320a221c0e639a05a62a4184728e04787f04794914502122108540800e8a9007b6805a80057800c41460d7310b3a8232a40f7340b62906124f11c08f284098314914502122108140800e8a9007b6a05a800578002e60d20208af340f142daa219100bc4068ca74adca8b2c71544914502122108140800e8a9007b6805a800578012d5882819d46815ec7122009ca3811e98b1483096e6828b8534914502120108540800e8a9007b6a05a8005780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74994502122108540800e8a9007b6a05a8015780"⟩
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
end Thomson18.Deletion.Images.Fall.S098.C004
