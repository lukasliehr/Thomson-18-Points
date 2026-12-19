import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S192

/-! Forest segment 192 occupies addresses 393216 to 395263 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S192
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 393216 395264 Forest.Seg.S192.here :=
  interval Forest.Seg.S192.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S192
