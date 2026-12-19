import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S051

/-! Forest segment 51 occupies addresses 104448 to 106495 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S051
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 104448 106496 Forest.Seg.S051.here :=
  interval Forest.Seg.S051.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S051
