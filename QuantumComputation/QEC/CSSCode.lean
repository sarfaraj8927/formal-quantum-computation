/-
Copyright 2026 Sarfaraj Khan

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a `License` at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import QuantumComputation.Maths.Basis
public import QuantumComputation.Maths.Matrix

/-!
# CSS codes over `ZMod 2` (Mathlib formulation)

This module aligns the `QuantumComputation.QEC` development with the
library's own conventions: binary assignments are `BitAssignment n`
(= `Fin n → ZMod 2`, from `QuantumComputation.Maths.Basis`), and parity
checks are Mathlib matrices over `ZMod 2`.

A `CSSCode` bundles two parity-check matrices `HX`, `HZ` on `n` qubits
with the commutation (orthogonality) condition `HX * HZᵀ = 0`. The
syndrome of an X-sector (resp. Z-sector) error assignment `e` is
`HZ *ᵥ e` (resp. `HX *ᵥ e`).

First instance: the Steane [[7,1,3]] code, whose X and Z sectors both
use the classical (7,4,3) Hamming parity-check matrix. Its orthogonality
holds because every row has weight 4 and every two rows overlap in
exactly 2 columns (both even), discharged by `decide`.

The Bool-list kernel in `QuantumComputation.QEC.GF2` remains the
executable mirror of these finite instances; bridging lemmas between
list `mulVec` and Mathlib `Matrix.mulVec` are future work (Phase 2b).
-/

@[expose] public section

open scoped Matrix

namespace QuantumComputation.QEC

/-- A CSS code on `n` qubits with `mX` X-checks and `mZ` Z-checks. -/
structure CSSCode where
  /-- Number of physical qubits. -/
  n : Nat
  /-- Number of X-type checks. -/
  mX : Nat
  /-- Number of Z-type checks. -/
  mZ : Nat
  /-- X-sector parity-check matrix. -/
  HX : Matrix (Fin mX) (Fin n) (ZMod 2)
  /-- Z-sector parity-check matrix. -/
  HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)
  /-- Commutation/orthogonality: X and Z checks commute. -/
  orth : HX * HZᵀ = 0

namespace CSSCode

variable (C : CSSCode)

/-- Syndrome of an X-sector error assignment (detected by Z-checks). -/
def syndromeX (e : BitAssignment C.n) : BitAssignment C.mZ :=
  C.HZ.mulVec e

/-- Syndrome of a Z-sector error assignment (detected by X-checks). -/
def syndromeZ (e : BitAssignment C.n) : BitAssignment C.mX :=
  C.HX.mulVec e

end CSSCode

/-- The Hamming (7,4,3) parity-check matrix over `ZMod 2` (3×7);
columns are the seven nonzero 3-bit vectors. -/
def hammingParity : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![0, 0, 0, 1, 1, 1, 1;
     0, 1, 1, 0, 0, 1, 1;
     1, 0, 1, 0, 1, 0, 1]

/-- The Steane [[7,1,3]] code: CSS code with both sectors given by the
Hamming parity-check matrix. Orthogonality `H * Hᵀ = 0` holds because
each row has even weight (4) and each pair of rows overlaps evenly (2). -/
def steane : CSSCode where
  n := 7
  mX := 3
  mZ := 3
  HX := hammingParity
  HZ := hammingParity
  orth := by decide

end QuantumComputation.QEC
