import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317416 through 317433 of forest segment 154 (11 roots,
walk cost 930). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C145
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨20,hex% "1bfe49d4702120100540a88200e9aa0a5002ac057401a372c4031d88891ea49601384af8a5c41a14b11a0d0314440a49d4702120100540a88200e9aa0a5002ac05710110485d12bcca3ac441b00d6414d008c87c4e9590657079a82b49d4702120100540a88200e9aa0a5002ac0570020e609e64452d5156020467545b043ca74ac0c30c2e11293c3c49d4702120100540a88200e9aa0a5000ac057100e30b509809e0710cb2a99102d27704826362519a0a7a3f307f49d4602120100540a88200e9aa0a5002ac057101053a804105267b1d16ae03204e51984e4c5e88300b5346707649d4502120100540a88200e9aa0a5002ac057101447b0a03256888e07709a1395e30b9315208b6c0c20332514a49d4502120100540a88200e9aa0a5002ac057000000000000000000000000000000000000000000000000023fe49d4502120100540a88200e9aa0a4002ac057100000000000000000000000000000000000000000000000023fe49d4502120100540a88200e9aa0a1002ac057100000000000000000000000000000000000000000000000023fe49d4502120100540a88200e9aa085202ac055100000000000000000000000000000000000000000000000023fe49d4502120100540a88200e9aa085002ac05710000000000000000000000000000000000000000000000001bfe49d4302120100540a8aa00ed880ad020520175010a72c4119d267960c69220094ef191d04c5483096d6039047249d4302120100540a8aa00ed880ad02052016501ed4b0e172222801441956649e2b838257a9a01106861b9007249d4302120100540a8aa00ed8802d02052017501ed4b0e172222801441956649e2b838257a9a01106861857d6849d4302120100540a8aa00ed8802d02052016501e64862c740ea42c441940d6aa2b030c879d30110657079107249d4302120100540a8aa00eca80ad02052017401e64862c740ea42c441940d6aa2b030c879d30110657045756849d4302120100540a8aa00eca802d02052016500e30b109789c0690ca2c570101693b8246362519a0a7a3a885149d4302120100540a88200e9aa0a5002ac0571000c1ac28308a9239517b60720466141c54300b49dea6c56e0234954702120100540a8aa00ed8802d020520175000829c6b4904c0c4cf6c1ca308811a1805c1c57a9a93c6900ad4954702120100540a8aa00ed8802d0205201650"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "849d4702100100540a88a00edaa0ad212a801550749d4702100100540a88a00edaa0a5212a805550649d4702120100540a8aa00edaa02d0148101750749d4702120100540a8aa00edaa02d2148101550"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702100100540a88a00edaa0ad012a801750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d4702100100540a88a00edaa0af012a800750"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "749d4702120100540a8aa00eda80ad0205201750"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "749d4702120100540a88200edaa0a5202ac05550849d4702120100540a88200edaa0a5a02ac05510"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "749d4702120100540a88200edaa0a5002ac05750"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "849d4702120100540a88200edaa0ad202ac01550"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C145
