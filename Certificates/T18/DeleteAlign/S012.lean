import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S012

/-! Forest segment 12 occupies addresses 24576 to 26623 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S012
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 24576 26624 Forest.Seg.S012.here :=
  interval Forest.Seg.S012.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S012
