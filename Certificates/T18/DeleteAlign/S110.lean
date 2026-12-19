import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S110

/-! Forest segment 110 occupies addresses 225280 to 227327 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S110
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 225280 227328 Forest.Seg.S110.here :=
  interval Forest.Seg.S110.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S110
