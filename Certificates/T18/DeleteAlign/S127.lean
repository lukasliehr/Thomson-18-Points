import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S127

/-! Forest segment 127 occupies addresses 260096 to 262143 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S127
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 260096 262144 Forest.Seg.S127.here :=
  interval Forest.Seg.S127.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S127
