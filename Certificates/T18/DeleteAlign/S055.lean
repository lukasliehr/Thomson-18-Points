import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S055

/-! Forest segment 55 occupies addresses 112640 to 114687 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S055
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 112640 114688 Forest.Seg.S055.here :=
  interval Forest.Seg.S055.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S055
