/-!
# Datos de la tabla periódica (118 elementos) para los cubitos individuales

Genera `tabla_periodica.json`: `lean --run TablaPeriodica.lean > tabla_periodica.json`.
Posición (fila, columna) de la tabla estándar de 18 grupos con lantánidos y actínidos en dos filas
aparte (La–Yb y Ac–No), y Lu y Lr bajo el Y; categoría por la convención de la tabla común (los casos
frontera están marcados `categoria_dudosa`); configuración electrónica de Madelung calculada aquí
(las excepciones conocidas están marcadas `excepcion_madelung`, sin dar la configuración real).
Nada de esto es dato derivado del corpus.
-/

def simbolos : Array String := #[
  "H","He","Li","Be","B","C","N","O","F","Ne","Na","Mg","Al","Si","P","S","Cl","Ar","K","Ca",
  "Sc","Ti","V","Cr","Mn","Fe","Co","Ni","Cu","Zn","Ga","Ge","As","Se","Br","Kr","Rb","Sr","Y","Zr",
  "Nb","Mo","Tc","Ru","Rh","Pd","Ag","Cd","In","Sn","Sb","Te","I","Xe","Cs","Ba","La","Ce","Pr","Nd",
  "Pm","Sm","Eu","Gd","Tb","Dy","Ho","Er","Tm","Yb","Lu","Hf","Ta","W","Re","Os","Ir","Pt","Au","Hg",
  "Tl","Pb","Bi","Po","At","Rn","Fr","Ra","Ac","Th","Pa","U","Np","Pu","Am","Cm","Bk","Cf","Es","Fm",
  "Md","No","Lr","Rf","Db","Sg","Bh","Hs","Mt","Ds","Rg","Cn","Nh","Fl","Mc","Lv","Ts","Og"]

def nombres : Array String := #[
  "Hidrógeno","Helio","Litio","Berilio","Boro","Carbono","Nitrógeno","Oxígeno","Flúor","Neón",
  "Sodio","Magnesio","Aluminio","Silicio","Fósforo","Azufre","Cloro","Argón","Potasio","Calcio",
  "Escandio","Titanio","Vanadio","Cromo","Manganeso","Hierro","Cobalto","Níquel","Cobre","Zinc",
  "Galio","Germanio","Arsénico","Selenio","Bromo","Criptón","Rubidio","Estroncio","Itrio","Circonio",
  "Niobio","Molibdeno","Tecnecio","Rutenio","Rodio","Paladio","Plata","Cadmio","Indio","Estaño",
  "Antimonio","Telurio","Yodo","Xenón","Cesio","Bario","Lantano","Cerio","Praseodimio","Neodimio",
  "Prometio","Samario","Europio","Gadolinio","Terbio","Disprosio","Holmio","Erbio","Tulio","Iterbio",
  "Lutecio","Hafnio","Tántalo","Wolframio","Renio","Osmio","Iridio","Platino","Oro","Mercurio",
  "Talio","Plomo","Bismuto","Polonio","Astato","Radón","Francio","Radio","Actinio","Torio",
  "Protactinio","Uranio","Neptunio","Plutonio","Americio","Curio","Berkelio","Californio","Einstenio","Fermio",
  "Mendelevio","Nobelio","Lawrencio","Rutherfordio","Dubnio","Seaborgio","Bohrio","Hassio","Meitnerio","Darmstadtio",
  "Roentgenio","Copernicio","Nihonio","Flerovio","Moscovio","Livermorio","Teneso","Oganesón"]

/-- Período (1–7) por rangos de Z. -/
def periodo (z : Nat) : Nat :=
  if z ≤ 2 then 1 else if z ≤ 10 then 2 else if z ≤ 18 then 3 else if z ≤ 36 then 4
  else if z ≤ 54 then 5 else if z ≤ 86 then 6 else 7

/-- Grupo (1–18) en la tabla; 0 para La–Yb y Ac–No (filas f aparte). Lu y Lr: grupo 3. -/
def grupo (z : Nat) : Nat :=
  if z == 1 then 1 else if z == 2 then 18
  else if z ≤ 4 then z - 2 else if z ≤ 10 then z + 8
  else if z ≤ 12 then z - 10 else if z ≤ 18 then z
  else if z ≤ 36 then z - 18
  else if z ≤ 54 then z - 36
  else if z ≤ 56 then z - 54
  else if z ≤ 70 then 0
  else if z ≤ 86 then z - 68
  else if z ≤ 88 then z - 86
  else if z ≤ 102 then 0
  else z - 100

/-- Fila de la rejilla: 1–7 la tabla principal; 9 la fila de lantánidos y 10 la de actínidos. -/
def fila (z : Nat) : Nat :=
  if 57 ≤ z ∧ z ≤ 70 then 9 else if 89 ≤ z ∧ z ≤ 102 then 10 else periodo z

/-- Columna de la rejilla: el grupo, o 4..17 en las filas f. -/
def columna (z : Nat) : Nat :=
  if 57 ≤ z ∧ z ≤ 70 then z - 57 + 4 else if 89 ≤ z ∧ z ≤ 102 then z - 89 + 4 else grupo z

def bloque (z : Nat) : String :=
  if z == 2 then "s"
  else if (57 ≤ z ∧ z ≤ 70) ∨ (89 ≤ z ∧ z ≤ 102) then "f"
  else
    let g := grupo z
    if g ≤ 2 then "s" else if g ≤ 12 then "d" else "p"

def categoria (z : Nat) : String :=
  if z == 1 then "no_metal"
  else if z == 2 ∨ z == 10 ∨ z == 18 ∨ z == 36 ∨ z == 54 ∨ z == 86 ∨ z == 118 then "gas_noble"
  else if z == 3 ∨ z == 11 ∨ z == 19 ∨ z == 37 ∨ z == 55 ∨ z == 87 then "metal_alcalino"
  else if z == 4 ∨ z == 12 ∨ z == 20 ∨ z == 38 ∨ z == 56 ∨ z == 88 then "metal_alcalinoterreo"
  else if 57 ≤ z ∧ z ≤ 71 then "lantanido"
  else if 89 ≤ z ∧ z ≤ 103 then "actinido"
  else if z == 9 ∨ z == 17 ∨ z == 35 ∨ z == 53 ∨ z == 85 ∨ z == 117 then "halogeno"
  else if z == 5 ∨ z == 14 ∨ z == 32 ∨ z == 33 ∨ z == 51 ∨ z == 52 then "metaloide"
  else if z == 6 ∨ z == 7 ∨ z == 8 ∨ z == 15 ∨ z == 16 ∨ z == 34 then "no_metal"
  else if z == 13 ∨ z == 31 ∨ z == 49 ∨ z == 50 ∨ z == 81 ∨ z == 82 ∨ z == 83 ∨ z == 84 then "otro_metal"
  else if 109 ≤ z then "desconocido"
  else "metal_transicion"

def categoriaDudosa (z : Nat) : Bool :=
  z == 84 ∨ z == 85 ∨ z == 71 ∨ z == 103 ∨ (104 ≤ z ∧ z ≤ 118)

def excepciones : List Nat :=
  [24, 29, 41, 42, 44, 45, 46, 47, 57, 58, 64, 78, 79, 89, 90, 91, 92, 93, 96, 103]

/-- Subcapas en orden de Madelung con su capacidad. -/
def subcapas : Array (String × Nat) := #[
  ("1s",2),("2s",2),("2p",6),("3s",2),("3p",6),("4s",2),("3d",10),("4p",6),("5s",2),("4d",10),
  ("5p",6),("6s",2),("4f",14),("5d",10),("6p",6),("7s",2),("5f",14),("6d",10),("7p",6)]

def configMadelung (z : Nat) : String := Id.run do
  let mut resto := z
  let mut partes : Array String := #[]
  for (nombre, cap) in subcapas do
    if resto > 0 then
      let n := min resto cap
      partes := partes.push (nombre ++ toString n)
      resto := resto - n
  return " ".intercalate partes.toList

def esc (s : String) : String := s

def elementoJson (i : Nat) : String :=
  let z := i + 1
  "{\"Z\":" ++ toString z ++ ",\"simbolo\":\"" ++ simbolos[i]! ++ "\",\"nombre\":\"" ++ nombres[i]! ++
  "\",\"periodo\":" ++ toString (periodo z) ++ ",\"grupo\":" ++ toString (grupo z) ++
  ",\"fila\":" ++ toString (fila z) ++ ",\"columna\":" ++ toString (columna z) ++
  ",\"bloque\":\"" ++ bloque z ++ "\",\"categoria\":\"" ++ categoria z ++ "\"" ++
  ",\"categoria_dudosa\":" ++ (if categoriaDudosa z then "true" else "false") ++
  ",\"config_madelung\":\"" ++ configMadelung z ++ "\"" ++
  ",\"excepcion_madelung\":" ++ (if excepciones.contains z then "true" else "false") ++
  ",\"electrones\":" ++ toString z ++
  ",\"cubo\":\"" ++ (if z ≤ 10 then "generable_skill_nrs3_cubo_elemento"
                     else "pendiente_faltan_slots_3s_3p_3d_4s") ++ "\"}"

def main : IO Unit := do
  IO.println "{\"nota\":\"Posiciones: tabla estandar de 18 grupos; La-Yb (Z=57-70) y Ac-No (Z=89-102) en filas 9 y 10, columnas 4..17; Lu (71) y Lr (103) en grupo 3. Categorias: convencion comun, casos frontera marcados. Configuraciones: Madelung ideal; las excepciones conocidas estan marcadas sin dar la configuracion real. No es dato derivado del corpus.\","
  IO.println "\"elementos\":["
  let n := simbolos.size
  for i in [0:n] do
    IO.println (elementoJson i ++ (if i + 1 < n then "," else ""))
  IO.println "]}"
