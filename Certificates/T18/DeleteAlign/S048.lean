import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S048

/-! Forest segment 48 occupies addresses 98304 to 100351 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S048
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 98304 100352 Forest.Seg.S048.here :=
  interval Forest.Seg.S048.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S048
