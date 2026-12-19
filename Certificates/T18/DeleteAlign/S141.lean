import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S141

/-! Forest segment 141 occupies addresses 288768 to 290815 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S141
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 288768 290816 Forest.Seg.S141.here :=
  interval Forest.Seg.S141.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S141
