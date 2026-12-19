import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S130

/-! Forest segment 130 occupies addresses 266240 to 268287 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S130
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 266240 268288 Forest.Seg.S130.here :=
  interval Forest.Seg.S130.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S130
