import T18.MarkedBoxCover4
import T18.MarkedBoxChecks

/-! Complete ordinary endpoint at −0.08. -/
namespace Thomson18.Marked.Box12.E4
noncomputable section

theorem signed : Cover.EndpointTest 4 :=
  endpoint_residual fun i j k hk hj hp ha hb =>
    List.all_eq_true.mp allOK (i,j,k) (coverage i j k hk hj hp ha hb)
#print axioms signed
end
end Thomson18.Marked.Box12.E4
