import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S165

/-! Forest segment 165 occupies addresses 337920 to 339967 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S165
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 337920 339968 Forest.Seg.S165.here :=
  interval Forest.Seg.S165.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S165
