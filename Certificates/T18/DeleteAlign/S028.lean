import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S028

/-! Forest segment 28 occupies addresses 57344 to 59391 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S028
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 57344 59392 Forest.Seg.S028.here :=
  interval Forest.Seg.S028.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S028
