import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S139

/-! Forest segment 139 occupies addresses 284672 to 286719 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S139
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 284672 286720 Forest.Seg.S139.here :=
  interval Forest.Seg.S139.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S139
