import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S164

/-! Forest segment 164 occupies addresses 335872 to 337919 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S164
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 335872 337920 Forest.Seg.S164.here :=
  interval Forest.Seg.S164.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S164
