import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S183

/-! Forest segment 183 occupies addresses 374784 to 376831 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S183
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 374784 376832 Forest.Seg.S183.here :=
  interval Forest.Seg.S183.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S183
