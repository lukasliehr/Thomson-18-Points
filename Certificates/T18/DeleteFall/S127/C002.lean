import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 260829 through 260865 of forest segment 127 (6 roots,
walk cost 497). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1c80916913c102c58d30cea32151215a0640233b84b7a783031691410a022140540a00eaa8ca828a008390aa080000000000000000000000000000000000000000000000023fe691410a022140540a00eaa8ca828a008390aa000654b151838223010b3b48f62c0a1388d794678062849ae19c4691410a022140540a00eaa88a828a008390aa080000000000000000000000000000000000000000000000023fe691410a022140540a00caa8ca828a008390aa080686a82c59e22801e47152649ca37b16e0c1401122869919ce2691410a020140540a00eaa8ca828a008390aa080000000000000000000000000000000000000000000000017fe681410a022140540a00f2a8ca82ca008390aa08000000000000000000000000000000000000000000000001bfe491410a022140540a00fa88ca82da002d000b880000000000000000000000000000000000000000000000017fe491410a022140540a00daa8ca82da002d000b88060321ab130243962e825ea28c246a980138ef3222b4c00c4ab491410a022140540a00da88ca82da002d000b8822d390af7410b1b0061242a8a98b81900125e46b8e30973dd46491410a022140540200faa0ca82da002d000b8820d390af72d111b0061242a4458b81940125e46b8e30973ed46491410a022140540200fa88ca82da002d000b881c7115716c02f020891994c62911581a121a027146f49c1c10e491410a022140540200daa8ca82da002d000b881c7115716c02f020891994c62911581a121a027146f49d29211491410a022140540200da88ca82da002d000b880000000000000000000000000000000000000000000000023fe481410a022140540a00daa8ca82ca808380aa080687282d61d6288204795263946f62d2e0c1401122869a024d4291410a022140540a00eaa8ca828a008390aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7691410a022140540a00faa8ca82da002d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6691410a022140540a00faa8ca82ca808390aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "86954102022148540a00faa8ca80d500178152087695410a023140540a00faa8ca805500839185088695410a023140540a00faa8ca80550182110788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695410a023140540a00faa8ca8015c18510a018"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S127.C002
