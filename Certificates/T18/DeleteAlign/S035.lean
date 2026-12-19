import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S035

/-! Forest segment 35 occupies addresses 71680 to 73727 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S035
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 71680 73728 Forest.Seg.S035.here :=
  interval Forest.Seg.S035.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S035
