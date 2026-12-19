import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S198

/-! Forest segment 198 occupies addresses 405504 to 407551 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S198
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 405504 407552 Forest.Seg.S198.here :=
  interval Forest.Seg.S198.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S198
