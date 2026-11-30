# Medidas a escala real para el visualizador ("Minecraft Chemistry")

Archivos: `escala_real.json` (datos) y `EscalaMedidas.lean` (lo genera:
`lean --run EscalaMedidas.lean > escala_real.json`). Sin dependencias; el cálculo es en Lean.

## Escala del cubo (versión 2, corregida)
- **El ladrillo es del orden de ℓ_P** (decisión del usuario: el piso de resolución es ℓ_P; los cubos son mucho menores
  que el núcleo y que el electrón). El valor exacto del paso no está fijado; aquí `a = ℓ_P = 1.616×10⁻³⁵ m` (cota inferior).
- Con `a = ℓ_P`: `1 Å = 6.187×10²⁴` celdas, `a₀ = 3.274×10²⁴`, radio del protón `5.2×10¹⁹`, longitud de Compton
  del electrón `2.389×10²²`, un paso dura `5.39×10⁻⁴⁴ s`.
- La escala `a = ħ/(m_e c) = 3.86×10⁻¹³ m` (versión 1, `escala_real_v1_compton.json`) queda solo como
  **alternativa NO adoptada**: ese paso es mayor que el núcleo.
- **Factor de visualización** (`visualizacion` en el JSON): 1 voxel de pantalla = 0.19144 Å = `1.18×10²⁴` ladrillos.
  Las coordenadas enteras pequeñas de las páginas son de pantalla, no escala física.

## Moléculas (sitios enteros de PANTALLA, átomo central en (0,0,0))
| molécula | enlace (Å) | enlace (celdas) | ángulo | sitios | enlace/ángulo en la red |
|---|---|---|---|---|---|
| H₂O | 0.9572 | 247.877 | 104.52° | O (0,0,0), H (±196,152,0) | 248.03 celdas, 104.41° |
| CO₂ | 1.1600 | 300.394 | 180° | C (0,0,0), O (±300,0,0) | 300.00 celdas, 180° |
| O₃ | 1.2717 | 329.320 | 116.78° | O (0,0,0), O (±280,173,0) | 329.13 celdas, 116.58° |

## Qué es dato y qué es cálculo (para no confundirlos)
- Las longitudes de enlace y los ángulos son **datos de laboratorio** (CRC / NIST CCCBDB), no los deriva el
  corpus. Verifica los valores contra la tabla de `R_e` de tu documento (`ACOPLAMIENTO_PARAMETROS...`).
- La conversión a celdas y los sitios enteros sí son cálculo exacto. El redondeo a sitio entero cambia la
  longitud de enlace en menos de 0.9 celdas (`≲ 0.2 %`) y el ángulo en `≲ 0.2°`; está en `en_la_red`.
- Una molécula real mide cientos de celdas por eje. Para mostrarla en una caja de 15³ hace falta un factor de
  visualización (por ejemplo `celdas_por_unidad = 300/15 = 20`); no es una escala física, solo de pantalla.

## Un cubo por elemento
Hay un cubo por cada elemento de la tabla periódica (118). El tamaño del cubo de cada elemento a escala real
es `radio_covalente_pm × 2.589605` celdas, con los radios de Alvarez 2013 de tu tabla.

## Lo que NO está aquí
No hay energías ni espectros: esto es solo geometría y escala. Lo cuantitativo de la red (cotas de energía del
hidrógeno) está en `NRS3Hidrogeno` y es solo para el hidrógeno monoelectrónico.

## Tabla periódica para los cubitos individuales (`tabla_periodica.json`, generada por `TablaPeriodica.lean`)
118 elementos, uno por cubo. Campos: `Z`, `simbolo`, `nombre`, `periodo`, `grupo`, `fila`/`columna` (rejilla de la tabla
estándar de 18 grupos; La–Yb y Ac–No en las filas 9 y 10, columnas 4..17; Lu y Lr bajo el Y), `bloque`, `categoria`
(11 categorías como la leyenda de la tabla), `categoria_dudosa` (casos frontera: Po, At, Lu, Lr, Z=104..118),
`config_madelung` (llenado ideal; suma Z), `excepcion_madelung` (20 elementos cuya configuración real difiere; la real
NO está aquí), `electrones`, y `cubo`: `generable_skill_nrs3_cubo_elemento` para Z ≤ 10 y
`pendiente_faltan_slots_3s_3p_3d_4s` para Z ≥ 11 (faltan los slots dentro de la caja; los decide el usuario).
Nombres y categorías: convención común, escritos a mano, no derivados del corpus; verifica contra la tabla de referencia.

## Constantes del universo Nx×Ny×Nz (`constantes.json`, generado por `Constantes.lean`)
Canon: el ladrillo es el cubo NRS³ 1×1×1; el universo es la caja Nx×Ny×Nz de ladrillos (lados independientes, como `cubeG dx dy dz`
en `Caja.lean`; el cúbico es un caso particular). `lean --run Constantes.lean [NxNyNz ...] > constantes.json` (ej. `15x15x15 11x11x21`;
sin argumentos: cubos N = 5, 7, …, 31). Lados impares ≥ 7 (el core 7³ = 343 debe caber; la correlación del hidrógeno de un electrón es 5³; núcleo en (0,0,0)).
Core saturante = 343 sitios (7×7×7: |x|,|y|,|z| ≤ 3, todos los boxes que no superan (4,4,4); decisión del usuario 2026-11-04). La saturación de la cota de Robertson es una singularidad del núcleo atómico (y de algunas partículas con condiciones saturantes): es la generalización de Bloch a todo átomo. Cada átomo de una molécula aporta sus 343 sitios saturados (simultáneamente estado y lugar) para soportar gaussianas y armónicos. Libres = Nx·Ny·Nz − 343 (15×15×15: 3375 sitios, 3032 libres; 7³: 343 sitios, 0 libres). Sustituye al core 3³ = 27 del 2026-11-03.
El checker de canon compara cada página con su fila; nadie teclea números.
