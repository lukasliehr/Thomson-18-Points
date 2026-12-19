import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S031

/-! Forest segment 31 occupies addresses 63488 to 65535 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S031
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 63488 65536 Forest.Seg.S031.here :=
  interval Forest.Seg.S031.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S031
