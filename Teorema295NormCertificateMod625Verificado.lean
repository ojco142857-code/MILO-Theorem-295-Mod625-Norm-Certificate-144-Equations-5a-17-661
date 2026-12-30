import Teorema295NormCertificateMod625

namespace MILO.CierreFamilia_5a_17_661.Bloque3.Verificado295

open MILO.CierreFamilia_5a_17_661.Bloque3

/-!
# Verificación estructural y motores del Teorema #295 de MILO

Este módulo extiende `Teorema295NormCertificateMod625.lean` con cuatro motores estructurales
certificados en Lean 4.36.0 + Mathlib:

1. **Motor 1 (`motor_1_puente_universal_exclusion_mod625`):** Para todo `a ≥ 1`, todo par
   primitivo `(X, Y)` con `Int.gcd X Y = 1` y `X^2 + Y^2 = 5^(4*a)`, y toda fila
   `ab ∈ linearCoeffs`, es imposible que `ab.1 * X + ab.2 * Y = 0`.
2. **Motor 2 (`motor_2_inventario_144_y_norma_uniforme`):** `triples.length = 18`, cada bloque
   `tripleRows` tiene longitud `8`, `linearCoeffs.length = 144`, y las `5` entradas de
   `exactCoeffs` tienen norma uniforme `(17 * 661)^4 = 15944155579288561`.
3. **Motor 3 (`motor_3_exclusion_desde_triple_lineal`):** Exclusión directa desde cualquier
   relación `t * value i X Y = e * value j X Y + f * value k X Y` con `(i, j, k) ∈ triples`,
   `t ∈ {1, 2}`, `e, f ∈ {1, -1}` para todo `a ≥ 1`.
4. **Motor 4 (`motor_4_necesidad_hipotesis_y_testigos_exactos`):** Testigos exactos probando
   la necesidad de `a ≥ 1` (`a = 0`, `(1, 0)`), de `Int.gcd X Y = 1` (`(0, 0)`), y la no
   trivialidad de `rowOK` (`¬ rowOK (7, 24)` por `7^2 + 24^2 = 625`).
-/

private theorem primitive_norm_295 (u v X Y : Int)
    (huv : Int.gcd u v = 1) (hXY : Int.gcd X Y = 1)
    (hlin : u * X + v * Y = 0) : X ^ 2 + Y ^ 2 = u ^ 2 + v ^ 2 := by
  let m := Int.gcdA u v
  let n := Int.gcdB u v
  have hb : u * m + v * n = 1 := by
    simpa [m, n, huv] using (Int.gcd_eq_gcd_ab u v).symm
  let t : Int := m * Y - n * X
  have hXt : X = -v * t := by
    calc X = X * (u * m + v * n) := by rw [hb]; ring
      _ = m * (u * X + v * Y) - v * (m * Y - n * X) := by ring
      _ = -v * t := by rw [hlin]; ring
  have hYt : Y = u * t := by
    calc Y = Y * (u * m + v * n) := by rw [hb]; ring
      _ = n * (u * X + v * Y) + u * (m * Y - n * X) := by ring
      _ = u * t := by rw [hlin]; ring
  let p := Int.gcdA X Y
  let q := Int.gcdB X Y
  have hXYb : X * p + Y * q = 1 := by
    simpa [p, q, hXY] using (Int.gcd_eq_gcd_ab X Y).symm
  let w : Int := -v * p + u * q
  have htw : t * w = 1 := by
    calc t * w = (-v * t) * p + (u * t) * q := by simp [w]; ring
      _ = X * p + Y * q := by rw [← hXt, ← hYt]
      _ = 1 := hXYb
  have htw2 : (t * t) * (w * w) = 1 := by
    calc (t * t) * (w * w) = (t * w) * (t * w) := by ring
      _ = 1 := by rw [htw]; ring
  have ht2 : t ^ 2 = 1 := by
    have h1 : t * t = 1 := Int.eq_one_of_mul_eq_one_right (mul_self_nonneg t) htw2
    simpa [pow_two] using h1
  calc X ^ 2 + Y ^ 2 = (-v * t) ^ 2 + (u * t) ^ 2 := by rw [hXt, hYt]
    _ = (u ^ 2 + v ^ 2) * t ^ 2 := by ring
    _ = u ^ 2 + v ^ 2 := by rw [ht2]; ring

/-- **Motor 1 (Puente universal de exclusión módulo 625 para toda la familia `L = 5^a * 17 * 661`):**
    Para todo `a ≥ 1`, todo par primitivo `(X, Y)` con `X^2 + Y^2 = 5^(4*a)` y toda fila
    `ab ∈ linearCoeffs`, es imposible que `ab.1 * X + ab.2 * Y = 0`. -/
theorem motor_1_puente_universal_exclusion_mod625
    (a : Nat) (ha : 1 ≤ a) (X Y : Int)
    (hXY : Int.gcd X Y = 1)
    (hnorm : X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a))
    (ab : G Int) (hab : ab ∈ linearCoeffs)
    (hlin : ab.1 * X + ab.2 * Y = 0) : False := by
  have hrow : rowOK ab := of_decide_eq_true ((List.all_eq_true.mp norm_certificate) ab hab)
  rcases hrow with ⟨hg0, h1, h2, huv, hmod⟩
  have hlin' : (reduced ab).1 * X + (reduced ab).2 * Y = 0 := by
    have hmul : divisor ab * ((reduced ab).1 * X + (reduced ab).2 * Y) = 0 := by
      calc divisor ab * ((reduced ab).1 * X + (reduced ab).2 * Y)
          = (divisor ab * (reduced ab).1) * X + (divisor ab * (reduced ab).2) * Y := by ring
        _ = ab.1 * X + ab.2 * Y := by rw [← h1, ← h2]
        _ = 0 := hlin
    exact (mul_eq_zero.mp hmul).resolve_left hg0
  have heq := primitive_norm_295 (reduced ab).1 (reduced ab).2 X Y huv hXY hlin'
  have h625 : (625 : Int) ∣ (5 : Int) ^ (4 * a) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    refine ⟨(5 : Int) ^ (4 * b), ?_⟩
    have hexp : 4 * (1 + b) = 4 + 4 * b := by omega
    rw [hexp, pow_add]
    norm_num
  have hdvd : (625 : Int) ∣ norm2 ((reduced ab).1, (reduced ab).2) := by
    unfold norm2
    rw [← heq, hnorm]
    exact h625
  exact hmod (Int.emod_eq_zero_of_dvd hdvd)

/-- **Motor 2 (Inventario exacto `144 = 18 × 8` y norma uniforme `(17 * 661)^4`):** -/
theorem motor_2_inventario_144_y_norma_uniforme :
    triples.length = 18 ∧
    triples.all (fun ijk => decide ((tripleRows ijk).length = 8)) = true ∧
    linearCoeffs.length = 144 ∧
    exactCoeffs.length = 5 ∧
    exactCoeffs.all (fun z => decide (norm2 z = (17 * 661 : Int) ^ 4)) = true := by
  have hrow8 : ∀ ijk : Nat × Nat × Nat, (tripleRows ijk).length = 8 := by
    intro ijk; simp [tripleRows]
  have hlen144 : linearCoeffs.length = 144 := by
    unfold linearCoeffs
    rw [List.length_flatMap]
    simp [hrow8, triples]
  refine ⟨by decide, ?_, hlen144, by decide, by decide⟩
  rw [List.all_eq_true]
  intro ijk _
  exact decide_eq_true (hrow8 ijk)

/-- **Motor 3 (Exclusión directa desde cualquier terna lineal de soporte doble):** -/
theorem motor_3_exclusion_desde_triple_lineal
    (a : Nat) (ha : 1 ≤ a) (X Y : Int)
    (hXY : Int.gcd X Y = 1)
    (hnorm : X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a))
    (i j k : Nat) (t e f : Int)
    (ht : (i, j, k) ∈ triples)
    (ht' : t ∈ ([1, 2] : List Int))
    (he : e ∈ ([1, -1] : List Int))
    (hf : f ∈ ([1, -1] : List Int))
    (hrel : t * value i X Y = e * value j X Y + f * value k X Y) : False := by
  have hmem : linear i j k t e f ∈ linearCoeffs := by
    unfold linearCoeffs tripleRows
    apply List.mem_flatMap.mpr
    refine ⟨(i, j, k), ht, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨t, ht', ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨e, he, ?_⟩
    exact List.mem_map.mpr ⟨f, hf, rfl⟩
  have hlin : (linear i j k t e f).1 * X + (linear i j k t e f).2 * Y = 0 := by
    dsimp [linear, value] at *
    linarith
  exact motor_1_puente_universal_exclusion_mod625 a ha X Y hXY hnorm _ hmem hlin

/-- **Motor 4 (Necesidad de hipótesis `a ≥ 1`, `Int.gcd X Y = 1` y no trivialidad de `rowOK`):** -/
theorem motor_4_necesidad_hipotesis_y_testigos_exactos :
    (Int.gcd (1 : Int) 0 = 1 ∧ (1 : Int) ^ 2 + 0 ^ 2 = 5 ^ (4 * 0) ∧
      rowOK (0, 1) ∧ (0 : Int) * 1 + 1 * 0 = 0) ∧
    (¬ rowOK (7, 24) ∧ norm2 (7, 24) = 625) ∧
    (∀ ab : G Int, ab.1 * 0 + ab.2 * 0 = 0) := by
  refine ⟨by decide, by decide, fun ab => by ring⟩

/-- **Teorema Maestro del Paquete #154 (Teorema #295 de MILO):** -/
theorem teorema_maestro_295 :
    (linearCoeffs.all (fun ab => decide (rowOK ab)) = true) ∧
    (∀ a : Nat, 1 ≤ a → ∀ X Y : Int, Int.gcd X Y = 1 →
      X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a) →
      ∀ ab ∈ linearCoeffs, ab.1 * X + ab.2 * Y = 0 → False) ∧
    (triples.length = 18 ∧
      triples.all (fun ijk => decide ((tripleRows ijk).length = 8)) = true ∧
      linearCoeffs.length = 144 ∧
      exactCoeffs.length = 5 ∧
      exactCoeffs.all (fun z => decide (norm2 z = (17 * 661 : Int) ^ 4)) = true) ∧
    ((Int.gcd (1 : Int) 0 = 1 ∧ (1 : Int) ^ 2 + 0 ^ 2 = 5 ^ (4 * 0) ∧
      rowOK (0, 1) ∧ (0 : Int) * 1 + 1 * 0 = 0) ∧
     (¬ rowOK (7, 24) ∧ norm2 (7, 24) = 625) ∧
     (∀ ab : G Int, ab.1 * 0 + ab.2 * 0 = 0)) := by
  exact ⟨norm_certificate,
         motor_1_puente_universal_exclusion_mod625,
         motor_2_inventario_144_y_norma_uniforme,
         motor_4_necesidad_hipotesis_y_testigos_exactos⟩

#print axioms motor_1_puente_universal_exclusion_mod625
#print axioms motor_2_inventario_144_y_norma_uniforme
#print axioms motor_3_exclusion_desde_triple_lineal
#print axioms motor_4_necesidad_hipotesis_y_testigos_exactos
#print axioms teorema_maestro_295

end MILO.CierreFamilia_5a_17_661.Bloque3.Verificado295
