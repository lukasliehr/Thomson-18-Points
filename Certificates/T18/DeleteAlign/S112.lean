import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S112

/-! Forest segment 112 occupies addresses 229376 to 231423 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S112
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 229376 231424 Forest.Seg.S112.here :=
  interval Forest.Seg.S112.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S112
