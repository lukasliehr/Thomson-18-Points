import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S070

/-! Forest segment 70 occupies addresses 143360 to 145407 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S070
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 143360 145408 Forest.Seg.S070.here :=
  interval Forest.Seg.S070.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S070
