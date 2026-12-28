import AstraLive.OscBase

noncomputable section
namespace NonnegativeControl

def steps : List ℂ → (ℕ → ℂ) → (ℕ → ℂ)
  | [], x => x
  | z :: zs, x => steps zs (stepSeq z x)

end NonnegativeControl
