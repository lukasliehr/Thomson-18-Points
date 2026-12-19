import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 185012 through 185014 of forest segment 90 (2 roots,
walk cost 145). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S090.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1e9219716c1ca40ce01142c62a29581a881cae13cc30931ac10695430a020140540a00e828caa2542138001f800a6440445016161e2e6a5e32b82419d2b13cd08b00d42b7e05a695430a020140540a00e828caa2502138001f80151320a31112b831ed704e081ca3219114b82f6a98b1006dc15695430a020140540a00e8288aa3542138001f801653a5b07c54c218610204e531606a229709e681ca120de3c6c695430a020140540a00e8288aa2542138001f801e9219716c1ca40ce01142c62a29581a881cae13cc3090ac464695430a020140540a00e808caa2542138001f801851a151741ab310e00a44f6280b4c50d138a7819e1193bfc0a695430a020140500a00e828caa3542138001f800076a984194460b92f4460b104867b40e28e08531693c4d8443695430a020140500a00e828caa2542138001f80151320a31112b831ed704e081ca3219114b82f6a98b1031bc5a695430a020140500a00e808caa3542138001f801230b10f83a225016521ccd4ad8a038a78b44120e0879bcdc3c695430a020140100a00e828caa3542138001f800cc42461289475b60e891e019424340e973d11589aa601a0008495430a020140540a00e828caa3542138001f801a7215f15b9893202312810601aa8a56241a0773c83285ff06c495430a020140540a00e828caa3540138001f80161425b07b147308a303891031626aa2973d072848680ffe84e495430a020140540a00e808caa3542138001f80000000000000000000000000000000000000000000000001ffe495430a020140500a00e828caa3542138001f801e20acf163a0848144198ad6262a02dc53a1a20907079b2c069495430a000140540a00e828caa3542138001f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "86954302020140540a00e828caa354216b8055086695430a020140540a00e828caa3542138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S090.C049
