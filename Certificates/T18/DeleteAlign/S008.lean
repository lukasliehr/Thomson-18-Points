import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S008

/-! Forest segment 8 occupies addresses 16384 to 18431 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S008
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 16384 18432 Forest.Seg.S008.here :=
  interval Forest.Seg.S008.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S008
