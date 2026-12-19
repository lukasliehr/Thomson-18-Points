import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S174

/-! Forest segment 174 occupies addresses 356352 to 358399 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S174
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 356352 358400 Forest.Seg.S174.here :=
  interval Forest.Seg.S174.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S174
