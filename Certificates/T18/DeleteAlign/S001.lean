import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S001

/-! Forest segment 1 occupies addresses 2048 to 4095 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S001
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 2048 4096 Forest.Seg.S001.here :=
  interval Forest.Seg.S001.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S001
