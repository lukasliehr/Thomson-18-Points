import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90985 through 90989 of forest segment 44 (5 roots,
walk cost 710). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C081
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe3198112020108520a40a855545270011f0078100000000000000000000000000000000000000000000000017fe3198112020108520a40a855515270011f0078100000000000000000000000000000000000000000000000023fe3198112020108520a40a855515270011d0078100000000000000000000000000000000000000000000000017fe3198112020108520a40a855455270011f0078100000000000000000000000000000000000000000000000023fe3198112020108520a40a855455270011d0078100000000000000000000000000000000000000000000000023fe3198112020108520a40a855455270011700681812a19cce63d702a0828840d1a14c02d30899cd395e4106018d03198112020108520a40a855445270011f0078100000000000000000000000000000000000000000000000023fe3198110020108520a40a855515270011f007810"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "87198112020108520a40a8555552700107007e1877198112020108520a40a8555552700117007a1877198112020108520a40a8555552700157006a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87198112020108520a40a855555270015f006818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77198112020108520a40a855555270011f007818"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C081
