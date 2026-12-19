import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 242063 through 242111 of forest segment 118 (12 roots,
walk cost 542). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C040
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1bfe49d4302120140540a00eaa8d880ad0205201790000000000000000000000000000000000000000000000001bfe49d4302120140540a00eaa8d880ac0205201790000000000000000000000000000000000000000000000001bfe49d4302120140540a00eaa8d8802d02052017901cc6a407419e5812235894129d317c06172d8a418820356d06949d4302120140540a00eaa09aa02d0148101780000000000000000000000000000000000000000000000001bfe49d4302120140540a00e2a8d880ad02052017900a330a2c2340e0c0e97a90b6986853002204af8ae0e3a41407b49d4302120140540a00e2a8d880ac02052017901110b469789c0390cb2c18a8096970480644e5199aa7a22ac4549d4302120140540a00e2a8d8802d020520179013151ca31110b831e6685c081ca11990f8a5c46a98b1017743849d4302120140140a00eaa89aa02d01481017801ec414908a5a3700e112cca5b2274c04053ca173503218c943e4954302120140540a00eaa0d880ad02052017901ec414908a5a3700e112cca5b2274c04053ca17350321a3dced4954302120140540a00eaa0d8802d0205201790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "649d4302120140540a00eaa8daa02d0148101790749d430a120140540a00eaa8daa08d0007901418749d430a120140540a00eaa89a808f0285200790749d430a120140540a00eaa89a808d0285201790849d430a120140540a00eaa89a008fc285201428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "849d4302120140540a00eaa8da80a54205205590849d4302120140540a00eaa88a80afc205068428649d4302120140540a00eaa8d8a0af0054200790849d4302120140540a00eaa88880afc054268520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4302120140540a00eaa8da80ad0205201790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "749d4302120140540a00eaa88080afc685245420849d4302120140540a00ea088a80afc0aa468520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C040
