/-
Copyright 2026 Sarfaraj Khan

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputation.QEC.GF2

/-!
# The (7,4,3) Hamming code over GF(2)

Parity-check matrix whose columns are the seven nonzero 3-bit vectors.
Theorems (kernel-checked by `decide` over finite instances):

* `HG_transpose_zero` (T2): `H * Gᵀ = 0`.
* `hamming_single_error_correct` (T3): every codeword combined with every
  error of weight ≤ 1 decodes back to the original codeword, via syndrome
  lookup (the syndrome of a unit error is its `H`-column).
-/

@[expose] public section

namespace QuantumComputation.QEC.Hamming

open QuantumComputation.QEC.GF2

/-- Parity-check matrix `H` (3×7). -/
def Hmat : Mat :=
  [[false, false, false, true,  true,  true,  true ],
   [false, true,  true,  false, false, true,  true ],
   [true,  false, true,  false, true,  false, true ]]

/-- Generator matrix `G` (4×7); rows computed from the GF(2) nullspace of `H`. -/
def Gmat : Mat :=
  [[true,  true,  true,  false, false, false, false],
   [true,  false, false, true,  true,  false, false],
   [false, true,  false, true,  false, true,  false],
   [true,  true,  false, true,  false, false, true ]]

/-- T2: `H * Gᵀ = 0`. -/
theorem HG_transpose_zero :
    mulMat Hmat (transpose Gmat) = zeroMat 3 4 := by
  decide

/-- Syndrome of a received word. -/
def syndrome (r : Vec) : Vec := mulVec Hmat r

/-- Error pattern for each syndrome: the unit vector at the position whose
`H`-column equals the syndrome (columns top-to-bottom:
001, 010, 011, 100, 101, 110, 111 for positions 1–7). -/
def errorForSyndrome : Vec -> Vec
  | [false, false, false] => [false,false,false,false,false,false,false]
  | [false, false, true ] => [true, false,false,false,false,false,false]
  | [false, true,  false] => [false,true, false,false,false,false,false]
  | [false, true,  true ] => [false,false,true, false,false,false,false]
  | [true,  false, false] => [false,false,false,true, false,false,false]
  | [true,  false, true ] => [false,false,false,false,true, false,false]
  | [true,  true,  false] => [false,false,false,false,false,true, false]
  | [true,  true,  true ] => [false,false,false,false,false,false,true ]
  | _ => [false,false,false,false,false,false,false]

/-- Syndrome decoder: XOR the estimated error out of the received word
(subtraction equals addition over GF(2)). -/
def decode (r : Vec) : Vec :=
  xorVec r (errorForSyndrome (syndrome r))

/-- The 16 codewords (all message combinations through `G`), listed explicitly. -/
def codewords : List Vec :=
  [ [false, false, false, false, false, false, false],
    [true,  true,  false, true,  false, false, true ],
    [false, true,  false, true,  false, true,  false],
    [true,  false, false, false, false, true,  true ],
    [true,  false, false, true,  true,  false, false],
    [false, true,  false, false, true,  false, true ],
    [true,  true,  false, false, true,  true,  false],
    [false, false, false, true,  true,  true,  true ],
    [true,  true,  true,  false, false, false, false],
    [false, false, true,  true,  false, false, true ],
    [true,  false, true,  true,  false, true,  false],
    [false, true,  true,  false, false, true,  true ],
    [false, true,  true,  true,  true,  false, false],
    [true,  false, true,  false, true,  false, true ],
    [false, false, true,  false, true,  true,  false],
    [true,  true,  true,  true,  true,  true,  true ] ]

/-- The 8 errors of weight 0 or 1. -/
def errorsLe1 : List Vec :=
  [ [false,false,false,false,false,false,false],
    [true, false,false,false,false,false,false],
    [false,true, false,false,false,false,false],
    [false,false,true, false,false,false,false],
    [false,false,false,true, false,false,false],
    [false,false,false,false,true, false,false],
    [false,false,false,false,false,true, false],
    [false,false,false,false,false,false,true ] ]

/-- T3 (single-error correction): every codeword combined with every
error of weight ≤ 1 decodes back to the original codeword.
Finite statement over 128 cases, discharged by kernel computation. -/
theorem hamming_single_error_correct :
    ∀ c ∈ codewords, ∀ e ∈ errorsLe1, weight e ≤ 1 -> decode (xorVec c e) = c := by
  decide

end QuantumComputation.QEC.Hamming
