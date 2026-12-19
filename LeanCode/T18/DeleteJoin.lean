import T18.DeleteCert

/-! Joining solved residual lists of the deletion segments. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final

theorem app {xs : List Whole.Block} {a b : List Graph} (h : Done xs a) (k : Done xs b) :
    Done xs (a ++ b) :=
  fun g hg => (List.mem_append.mp hg).elim (h g) (k g)

theorem none {xs : List Whole.Block} : Done xs [] := fun _ h => nomatch h

#print axioms app
end Thomson18.Deletion.Images.Final
