import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S082

/-! Forest segment 82 occupies addresses 167936 to 169983 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S082
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 167936 169984 Forest.Seg.S082.here :=
  interval Forest.Seg.S082.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S082
