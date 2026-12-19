import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 339871 through 339873 of forest segment 165 (2 roots,
walk cost 350). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S165.C050
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1a60312f5446e21ca25a030501888b86b688d029d240bddf046519450a021140520a8aaa1428426a04e8000a2820f12c2d2b0111b94821d2644606629c50904058cef6a43ac3c519450a02114052088aaa1528426a04e8000a2816c0a8f143c50034861b8a9621423422e02da40946979d0f482519450a02114052088aaa1520426a04e8004a28122341848a9a370101794eb5b8674b40a8942f131102198cc6b519450a02114052088aa81528426a24e8000a281ac29c8f1b8110c0ca125684198a8c024101c57b5633a40b01f519450a02114052088aa81520426a24e8004a280000000000000000000000000000000000000000000000023fe511450a021140520a8aaa1428426a04e8000a28000000000000000000000000000000000000000000000001ffe119450a021140520a8aaa1528426a04e8000a2816c0a8ef44051034861b8a9429823422e02da40946979d15482119450a021140520a8aaa1520426a04e8004a280000000000000000000000000000000000000000000000023fe119450a021140520a8aaa1520426a04e0004a280803ade98a9c3688a1620d0581a938dca609e12c506243fbc6b119450a021140520a8aa81520426a24e8004a280000000000000000000000000000000000000000000000023fe119450a021140520a8aa81520426a24e8004a2020f12c2d2b0111b94821d2644606629c50904058cef6a550908119450a021140520a8aa81520426a24e0004a28"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7519450a021140520a8aaa1528426a24e8200a28"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6519450a021140520a8aaa1528426a24e8004a28"⟩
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
end Thomson18.Deletion.Images.Fall.S165.C050
