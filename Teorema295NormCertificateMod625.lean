import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace MILO.CierreFamilia_5a_17_661.Bloque3

/-!
# Teorema #295 de MILO (`norm_certificate`)

Extracto autocontenido del Teorema `#295` del Índice Maestro de MILO, procedente de
`FORMAL_N3/Codigo01_MILO661_Bloque3_C2_Normas_Ensamblaje.lean` (Código #1, Bloque Modular 3,
líneas 232–340).

Certifica las `144` ecuaciones lineales (`18` ternas × `8` combinaciones de signos y pesos)
del soporte doble en la familia infinita `L = 5^a * 17 * 661` (`a ≥ 1`), demostrando que
cada fila reducida `(u, v)` es no nula, primitiva (`Int.gcd u v = 1`) y satisface
`(u^2 + v^2) % 625 ≠ 0`.
-/

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

def orient {R : Type*} [CommRing R] (z : G R) (b : Bool) : G R :=
  if b then gc z else z

def signsB : List Bool := [false, true]

def N : Int := 17 ^ 2 * 661 ^ 2

def exactCoeffs : List (G Int) :=
  signsB.flatMap (fun e => signsB.map fun f =>
    let z := gm (orient (gp (1, 4) 4) e) (orient (gp (6, 25) 4) f)
    (z.2, z.1)) ++ [(0, N)]

def ec (i : Nat) : G Int := (exactCoeffs[i]?).getD (0, 0)

def linear (i j k : Nat) (t e f : Int) : G Int :=
  (t * (ec i).1 - e * (ec j).1 - f * (ec k).1,
   t * (ec i).2 - e * (ec j).2 - f * (ec k).2)

def value (i : Nat) (X Y : Int) : Int := (ec i).1 * X + (ec i).2 * Y

def triples : List (Nat × Nat × Nat) :=
  [(0, 1, 4), (1, 0, 4), (4, 0, 1), (0, 2, 4), (2, 0, 4), (4, 0, 2),
   (0, 3, 4), (3, 0, 4), (4, 0, 3), (1, 2, 4), (2, 1, 4), (4, 1, 2),
   (1, 3, 4), (3, 1, 4), (4, 1, 3), (2, 3, 4), (3, 2, 4), (4, 2, 3)]

def tripleRows (ijk : Nat × Nat × Nat) : List (G Int) :=
  ([1, 2] : List Int).flatMap fun t =>
    ([1, -1] : List Int).flatMap fun e =>
      ([1, -1] : List Int).map fun f => linear ijk.1 ijk.2.1 ijk.2.2 t e f

def linearCoeffs : List (G Int) :=
  triples.flatMap tripleRows

def divisor (ab : G Int) : Int := Int.gcd ab.1 ab.2
def reduced (ab : G Int) : G Int := (ab.1 / divisor ab, ab.2 / divisor ab)
def norm2 (z : G Int) : Int := z.1 ^ 2 + z.2 ^ 2

abbrev rowOK (ab : G Int) : Prop :=
  let g := divisor ab
  let u := (reduced ab).1
  let v := (reduced ab).2
  g ≠ 0 ∧ ab.1 = g * u ∧ ab.2 = g * v ∧ Int.gcd u v = 1 ∧
    norm2 (u, v) % 625 ≠ 0

private def tripleNormOK (ijk : Nat × Nat × Nat) : Bool :=
  (tripleRows ijk).all fun ab => decide (rowOK ab)

private theorem tok_0 : tripleNormOK (0, 1, 4) = true := by decide
private theorem tok_1 : tripleNormOK (1, 0, 4) = true := by decide
private theorem tok_2 : tripleNormOK (4, 0, 1) = true := by decide
private theorem tok_3 : tripleNormOK (0, 2, 4) = true := by decide
private theorem tok_4 : tripleNormOK (2, 0, 4) = true := by decide
private theorem tok_5 : tripleNormOK (4, 0, 2) = true := by decide
private theorem tok_6 : tripleNormOK (0, 3, 4) = true := by decide
private theorem tok_7 : tripleNormOK (3, 0, 4) = true := by decide
private theorem tok_8 : tripleNormOK (4, 0, 3) = true := by decide
private theorem tok_9 : tripleNormOK (1, 2, 4) = true := by decide
private theorem tok_10 : tripleNormOK (2, 1, 4) = true := by decide
private theorem tok_11 : tripleNormOK (4, 1, 2) = true := by decide
private theorem tok_12 : tripleNormOK (1, 3, 4) = true := by decide
private theorem tok_13 : tripleNormOK (3, 1, 4) = true := by decide
private theorem tok_14 : tripleNormOK (4, 1, 3) = true := by decide
private theorem tok_15 : tripleNormOK (2, 3, 4) = true := by decide
private theorem tok_16 : tripleNormOK (3, 2, 4) = true := by decide
private theorem tok_17 : tripleNormOK (4, 2, 3) = true := by decide

private theorem all_triples_ok : triples.all tripleNormOK = true := by
  simp [triples, tok_0, tok_1, tok_2, tok_3, tok_4, tok_5, tok_6, tok_7, tok_8,
        tok_9, tok_10, tok_11, tok_12, tok_13, tok_14, tok_15, tok_16, tok_17]

/-- **Teorema #295 de MILO (`norm_certificate`)**:
    Las `144` filas de `linearCoeffs` en la familia `L = 5^a * 17 * 661` satisfacen `rowOK`. -/
theorem norm_certificate : linearCoeffs.all (fun ab => decide (rowOK ab)) = true := by
  rw [List.all_eq_true]
  intro ab hab
  rcases List.mem_flatMap.mp hab with ⟨ijk, hijk, hmem⟩
  have h1 := (List.all_eq_true.mp all_triples_ok) ijk hijk
  exact (List.all_eq_true.mp h1) ab hmem

#print axioms norm_certificate

end MILO.CierreFamilia_5a_17_661.Bloque3
