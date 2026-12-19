import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S203

/-! Forest segment 203 occupies addresses 415744 to 417791 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S203
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 415744 417792 Forest.Seg.S203.here :=
  interval Forest.Seg.S203.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S203
