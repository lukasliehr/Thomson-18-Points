import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S178

/-! Forest segment 178 occupies addresses 364544 to 366591 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S178
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 364544 366592 Forest.Seg.S178.here :=
  interval Forest.Seg.S178.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S178
