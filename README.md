# Marco Teórico (`marco-teorico`)

Empaquetado unificado de los módulos de **contrafuerte** que sostienen la cadena formal NRS³ (`01..10`) sin saturar el mosaico principal de [`naype888-cloud`](https://github.com/naype888-cloud/naype888-cloud).

---

## Índice de módulos empaquetados

| # | Módulo | Tema / Función | Archivos Lean | Scripts Python |
|:--|:--|:--|--:|--:|
| 15 | [`nrs3-penrose`](./nrs3-penrose/) | Teoremas de singularidad / Penrose | 3 | 2 |
| 16 | [`nrs3-uncertainty-cone`](./nrs3-uncertainty-cone/) | Cono de incertidumbre causal | 7 | 2 |
| 17 | [`nrs3-defect-curvature`](./nrs3-defect-curvature/) | Curvatura por defectos en red | 7 | 5 |
| 18 | [`nrs3-hopf`](./nrs3-hopf/) | Fibración de Hopf en NRS³ | 69 | 1 |
| 19 | [`nrs3-poincare`](./nrs3-poincare/) | Grupo y simetría de Poincaré | 4 | 2 |
| 20 | [`nrs3-pauli-dirac`](./nrs3-pauli-dirac/) | Espinores de Pauli–Dirac discretos | 5 | 4 |
| 21 | [`nrs3-pauli`](./nrs3-pauli/) | Matrices y álgebra de Pauli | 3 | 2 |
| 22 | [`nrs3-hidrogeno`](./nrs3-hidrogeno/) | Visualizador / espectro del hidrógeno | 44 | 1 |
| 23 | [`nrs3-tritoro`](./nrs3-tritoro/) | Geometría en tritoro T³ | 87 | 0 |
| 24 | [`nrs3-cramer-rao`](./nrs3-cramer-rao/) | Cota base de Cramér–Rao | 3 | 3 |
| 25 | [`nrs3-cube`](./nrs3-cube/) | Cubo canónico NRS³ | 0 | 0 |
| 26 | [`nrs3-dark`](./nrs3-dark/) | Sector oscuro / fluctuación | 4 | 0 |
| 27 | [`nrs3-variations`](./nrs3-variations/) | Cálculo variacional discreto | 0 | 0 |

**Total:** 13 módulos · 236 archivos `.lean` · 22 scripts `.py`.

---

## Relación con el mosaico principal (`00..10`)

- **`00 · bacqm-systems`** — Motor operativo y substrato físico.
- **`01..10`** — Cadena deductiva principal (NRS³ → Gołąb → Tiempo propio → Cramér–Rao → YM Mass Gap → Horizonte de bits → Quantum Information → Cristales → Tight-binding → Completitud).
- **`marco-teorico` (este repositorio)** — Contrafuerte técnico de lemas, simetrías, espinores, visualizadores y geometrías auxiliares.
