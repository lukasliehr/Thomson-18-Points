import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S144

/-! Forest segment 144 occupies addresses 294912 to 296959 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S144
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 294912 296960 Forest.Seg.S144.here :=
  interval Forest.Seg.S144.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S144
