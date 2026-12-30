# Teorema #295 de MILO — Certificación módulo $625$ de las $144$ ecuaciones del soporte doble para $L = 5^a \cdot 17 \cdot 661$

## Español

### Descripción científica

Este repositorio autocontenido certifica en **Lean 4.36.0 + Mathlib** y **SymPy** el **Teorema #295** del Índice Maestro del proyecto **MILO** (`MILO.CierreFamilia_5a_17_661.Bloque3.norm_certificate`, Código #1, Bloque Modular 3, extraído de `FORMAL_N3/Codigo01_MILO661_Bloque3_C2_Normas_Ensamblaje.lean`, líneas 232–340).

En el estudio de cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distintos y primitivos con las ocho sumas mágicas iguales) dentro del **Nivel 3** ($N_3$, $\omega(E) = 3$), el Teorema `#295` certifica las **`144` ecuaciones lineales** (`18` ternas $\times$ `8` combinaciones de pesos y signos) del soporte doble de la familia infinita $L = 5^a \cdot 17 \cdot 661$ ($a \ge 1$), demostrando que cada fila reducida $(u, v)$ es no nula, primitiva ($\gcd(u, v) = 1$) y satisface $(u^2 + v^2) \bmod 625 \neq 0$.

### Enunciado formal y extensión estructural

- **Teorema `#295` (`norm_certificate`):** `linearCoeffs.all (fun ab => decide (rowOK ab)) = true` sobre las `144` filas de soporte doble de $L = 5^a \cdot 17 \cdot 661$.
- **Motor 1 (`motor_1_puente_universal_exclusion_mod625`):** puente diofántico universal: para todo $a \ge 1$, todo par primitivo $(X, Y)$ con $X^2 + Y^2 = 5^{4a}$ y toda fila $\mathrm{ab} \in \mathrm{linearCoeffs}$, es imposible que $\mathrm{ab}_1 X + \mathrm{ab}_2 Y = 0$.
- **Motor 2 (`motor_2_inventario_144_y_norma_uniforme`):** verifica (`[propext, Quot.sound]`) `18` ternas, `8` filas por terna, `144` ecuaciones totales y norma uniforme $(17 \cdot 661)^4 = 15\,944\,155\,579\,288\,561$ en las `5` entradas de `exactCoeffs`.
- **Motor 3 (`motor_3_exclusion_desde_triple_lineal`):** exclusión directa desde cualquier relación lineal $t \cdot \mathrm{value}(i, X, Y) = e \cdot \mathrm{value}(j, X, Y) + f \cdot \mathrm{value}(k, X, Y)$ para todo $a \ge 1$.
- **Motor 4 (`motor_4_necesidad_hipotesis_y_testigos_exactos`):** necesidad de $a \ge 1$ ($a = 0$, $(1, 0)$), de $\gcd(X, Y) = 1$ ($(0, 0)$), y no trivialidad de `rowOK` ($\neg \mathrm{rowOK}(7, 24)$ porque $7^2 + 24^2 = 625$).

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente el bloque de normas módulo $625$ del soporte doble para la familia infinita $L = 5^a \cdot 17 \cdot 661$ ($a \ge 1$). No cierra por sí solo otras familias primas, ni el cierre global de $N_3$, ni el problema general $9/9$ con $\omega(E) \ge 4$.

### Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_295.pdf` / `Articulo_Cientifico_Teorema_295.tex`
2. `Demostracion_Completa_Teorema_295.pdf` / `Demostracion_Completa_Teorema_295.tex`
3. `Teorema295NormCertificateMod625.lean` (extracto puro autocontenido del Teorema `#295`)
4. `Teorema295NormCertificateMod625Verificado.lean` (Motores 1–4 y `teorema_maestro_295`)
5. `README.md`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` (`leanprover/lean4:v4.36.0`)

---

## English

### Scientific Description

This self-contained repository formally certifies in **Lean 4.36.0 + Mathlib** and **SymPy** **Theorem #295** of the **MILO** Master Index (`MILO.CierreFamilia_5a_17_661.Bloque3.norm_certificate`, Code #1, Modular Block 3, extracted from `FORMAL_N3/Codigo01_MILO661_Bloque3_C2_Normas_Ensamblaje.lean`, lines 232–340).

Theorem `#295` certifies all **`144` double-support linear equations** (`18` triples $\times$ `8` sign/weight combinations) for the infinite family $L = 5^a \cdot 17 \cdot 661$ ($a \ge 1$), proving that every reduced row $(u, v)$ is non-zero, primitive ($\gcd(u, v) = 1$), and satisfies $(u^2 + v^2) \bmod 625 \neq 0$, universally excluding all primitive solutions of $X^2 + Y^2 = 5^{4a}$ for every $a \ge 1$.

### Honest Scope Delimitation

This theorem closes the modulo-$625$ double-support norm block for the infinite family $L = 5^a \cdot 17 \cdot 661$ ($a \ge 1$). It does not by itself close other prime families, global Level 3 ($N_3$), or the general $9/9$ problem for $\omega(E) \ge 4$.

### Author

- **Guillermo Antonio Rojas Avilés** — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)
