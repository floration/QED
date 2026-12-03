import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic

namespace QEDE060

namespace SpectrumData

abbrev Spectrum := ℕ × ℕ × ℕ × ℕ

private def validSpectrum (s : Spectrum) : Bool :=
  let (a, b, c, d) := s
  a + b + c + d == 5 && 0 < a + b && 0 < c + d && 0 < a + c && 0 < b + d

def spectra : List Spectrum :=
  ((List.range 6).flatMap fun a =>
    (List.range (6 - a)).flatMap fun b =>
      (List.range (6 - a - b)).map fun c => (a, b, c, 5 - a - b - c)).filter validSpectrum

def weight (s : Spectrum) : ℕ :=
  120 / (s.1.factorial * s.2.1.factorial * s.2.2.1.factorial * s.2.2.2.factorial)

def coord (i : Fin 4) (s : Spectrum) : ℕ :=
  ![s.1, s.2.1, s.2.2.1, s.2.2.2] i

def monomial (x : Fin 4 → ℕ) (s : Spectrum) : ℕ :=
  x 0 ^ s.1 * x 1 ^ s.2.1 * x 2 ^ s.2.2.1 * x 3 ^ s.2.2.2

def evaluate (x : Fin 4 → ℕ) (f : Spectrum → ℕ) : ℕ :=
  (spectra.map fun s => weight s * f s * monomial x s).sum

end SpectrumData

/-- The partition polynomial evaluated over the natural numbers. -/
def partitionNat (x : Fin 4 → ℕ) : ℕ :=
  SpectrumData.evaluate x (fun _ => 1)

/-- The first unnormalized spectrum moment evaluated over the natural numbers. -/
def firstMomentNat (x : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  SpectrumData.evaluate x (SpectrumData.coord i)

end QEDE060
