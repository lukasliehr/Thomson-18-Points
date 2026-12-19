import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S024

/-! Forest segment 24 occupies addresses 49152 to 51199 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S024
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 49152 51200 Forest.Seg.S024.here :=
  interval Forest.Seg.S024.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S024
