import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S096

/-! Forest segment 96 occupies addresses 196608 to 198655 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S096
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 196608 198656 Forest.Seg.S096.here :=
  interval Forest.Seg.S096.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S096
