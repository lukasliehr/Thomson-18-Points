import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S175

/-! Forest segment 175 occupies addresses 358400 to 360447 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S175
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 358400 360448 Forest.Seg.S175.here :=
  interval Forest.Seg.S175.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S175
