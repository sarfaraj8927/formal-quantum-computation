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

/-!
# GF(2) vectors and matrices (Bool representation)

Minimal finite-field kernel for syndrome decoding: vectors and matrices over
GF(2) represented with `Bool` (`true = 1`, `false = 0`; addition is Boolean
xor `!=`, multiplication is `&&`). No Mathlib import is needed for this file,
so the finite Hamming-code instances in `QuantumComputation.QEC.Hamming`
can be discharged by kernel computation (`decide`).

This module was contributed from M.Tech midterm research on low-latency
decoding for quantum LDPC codes (Vidyasagar University). It is intended as
the verified algebraic layer beneath syndrome/candidate checking:
any decoder heuristic (belief propagation, OSD, clustering) is wrapped by
`QuantumComputation.QEC.Checker.verifyCandidate`, whose soundness is proved
(T4), while the heuristic search itself remains unverified.
-/

@[expose] public section

namespace QuantumComputation.QEC.GF2

/-- A binary vector as a list of bits (`true = 1`, `false = 0`). -/
abbrev Vec := List Bool

/-- A binary matrix as a list of row vectors. -/
abbrev Mat := List (List Bool)

/-- Parity (XOR fold) of a list of bits. -/
def parity (xs : List Bool) : Bool :=
  xs.foldl (fun acc x => acc != x) false

/-- Dot product over GF(2) of a matrix row with a vector. -/
def rowDot (row e : Vec) : Bool :=
  parity (row.zipWith (fun h x => h && x) e)

/-- Matrix-vector multiplication over GF(2): `(H * e)_i = XOR_j H_ij * e_j`. -/
def mulVec (H : Mat) (e : Vec) : Vec :=
  H.map fun row => rowDot row e

/-- Transpose of a matrix given as a list of rows. Assumes rectangular
input (all rows equal length), as for parity-check/generator matrices;
missing entries default to `false`. Defined by column extraction to
avoid nested structural recursion on lists of lists. -/
def transpose (M : Mat) : Mat :=
  let w := M.foldl (fun acc row => max acc row.length) 0
  (List.range w).map fun j => M.map fun row => row.getD j false

/-- Matrix-matrix multiplication over GF(2). -/
def mulMat (A B : Mat) : Mat :=
  A.map fun row => (transpose B).map (rowDot row)

/-- The zero matrix with `rows` rows and `cols` columns. -/
def zeroMat (rows cols : Nat) : Mat :=
  List.replicate rows (List.replicate cols false)

/-- Hamming weight (number of `true` entries). -/
def weight (xs : List Bool) : Nat :=
  xs.foldl (fun acc x => acc + (if x then 1 else 0)) 0

/-- Entrywise XOR of two vectors (error added to a word, over GF(2)). -/
def xorVec (a b : Vec) : Vec :=
  a.zipWith (fun x y => x != y) b

end QuantumComputation.QEC.GF2
