module

public import Defect.SmallCover
public import Defect.LargeFinish

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
namespace Spectrum.Records

/-- Exact cardinality over all positive nonsquarefree moduli in the specified cubic tail.
    There is no upper cap on the searched modulus in either statement. -/
theorem exact_records : Arithmetic.Size (Preimage 16799) 4 ∧ Arithmetic.Size (Preimage 720719999) 15 :=
  ⟨Small.exact, Large.exact⟩

end Spectrum.Records
