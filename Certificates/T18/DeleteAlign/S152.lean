import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S152

/-! Forest segment 152 occupies addresses 311296 to 313343 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S152
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 311296 313344 Forest.Seg.S152.here :=
  interval Forest.Seg.S152.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S152
