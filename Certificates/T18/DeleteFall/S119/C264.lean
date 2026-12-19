import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245746 through 245746 of forest segment 119 (1 roots,
walk cost 368). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C264
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe4994102022140560a40ea08ca82d5015500aa402204ada80b8af2406c119478990a691c17b00249ca35c25101f4994102022140560a40ea08ca80d5015500aa40000000000000000000000000000000000000000000000001bfe4994102022140560a40e808ca82d5015500aa4022158daa2b88f0404c320e98990a691ec008235a5c581d928d04994102022140560a40e808ca80d5015500aa400000000000000000000000000000000000000000000000013fe4994102022140560a40e208ca82d5015500aa402016a5650305143cea30dc4444c17a9a471ca36004982d35c974994102022140540a40e8089a80d5415500aa401c4808ec2b4111bd485852643cd153065091a05c0ee1267002b4194102022140560a40ea08ca82d5015500aa400000000000000000000000000000000000000000000000023fe4194102022140560a40e808ca82d5015500aa402203a6062b08d1b84f0a90b8b48642802705ec5a4e51c3e71874194102022140560a40e208ca82d5015500aa40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74994102022140560a40ea08da82d5415500aa40"⟩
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
end Thomson18.Deletion.Images.Fall.S119.C264
