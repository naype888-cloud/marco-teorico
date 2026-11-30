/-!
# Medidas a escala real, versión 2 (genera `escala_real.json`)

`lean --run EscalaMedidas.lean > escala_real.json`. Sin dependencias; cálculo en Lean (Float).

**El ladrillo es del orden de ℓ_P** (decisión del usuario: el piso de resolución es ℓ_P y los cubos son mucho
menores que el núcleo y que el electrón). El paso de Compton `ħ/(m_e c)` (mayor que el núcleo) queda solo como
escala alternativa. Las coordenadas enteras pequeñas de las páginas son un FACTOR DE VISUALIZACIÓN, no física.
Longitudes de enlace y ángulos: datos de laboratorio (CRC/NIST), no los deriva el corpus.
-/

def hbarc_eV_m : Float := 1.973269804e-7
def mec2_eV : Float := 510998.95
def lP_m : Float := 1.616255e-35
def a0_m : Float := 5.29177210903e-11
def rp_m : Float := 8.41e-16            -- radio de carga del protón ≈ 0.841 fm
def c_ms : Float := 299792458
def A_m : Float := 1e-10
def pi : Float := 3.14159265358979323846
def compton_m : Float := hbarc_eV_m / mec2_eV

def sci (x : Float) : String :=
  let e : Int := (Float.floor (Float.log10 x)).toInt64.toInt
  let m := x / Float.pow 10 (Float.ofInt e)
  toString m ++ "e" ++ toString e

def f (x : Float) : String := toString x

def norm3 (p : Int × Int × Int) : Float :=
  let x := Float.ofInt p.1; let y := Float.ofInt p.2.1; let z := Float.ofInt p.2.2
  Float.sqrt (x*x + y*y + z*z)

def dist (p q : Int × Int × Int) : Float :=
  norm3 (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)

def angleDeg (p q : Int × Int × Int) : Float :=
  let dot := Float.ofInt (p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2)
  Float.acos (dot / (norm3 p * norm3 q)) * 180 / pi

/-- Conversiones de una escala de paso `a` (m): cuántas celdas mide cada longitud. -/
def conversiones (a : Float) : String :=
  "{\"paso_m\":" ++ sci a ++ ",\"angstrom_en_celdas\":" ++ sci (A_m / a) ++
  ",\"radio_bohr_en_celdas\":" ++ sci (a0_m / a) ++ ",\"radio_proton_en_celdas\":" ++ sci (rp_m / a) ++
  ",\"compton_electron_en_celdas\":" ++ sci (compton_m / a) ++
  ",\"duracion_paso_s\":" ++ sci (a / c_ms) ++ "}"

def sitioJson (el : String) (p : Int × Int × Int) : String :=
  "{\"el\":\"" ++ el ++ "\",\"sitio\":[" ++ toString p.1 ++ "," ++ toString p.2.1 ++ "," ++ toString p.2.2 ++ "]}"

/-- Molécula con los dos ligandos en sitios enteros de PANTALLA (1 voxel = `vox` Å). -/
def molecula (name central lig : String) (dA angReal : Float) (u v : Int × Int × Int) (vox : Float)
    (fuente : String) : String :=
  let o : Int × Int × Int := (0, 0, 0)
  let lu := norm3 u * vox
  let lv := norm3 v * vox
  "{\"molecula\":\"" ++ name ++ "\",\"enlace_A\":" ++ f dA ++ ",\"angulo_grados\":" ++ f angReal ++
  ",\"enlace_en_celdas_lP\":" ++ sci (dA * A_m / lP_m) ++
  ",\"atomos_pantalla\":[" ++ sitioJson central o ++ "," ++ sitioJson lig u ++ "," ++ sitioJson lig v ++ "]" ++
  ",\"en_pantalla\":{\"enlace1_A\":" ++ f lu ++ ",\"enlace2_A\":" ++ f lv ++
  ",\"angulo_grados\":" ++ f (angleDeg u v) ++ "},\"fuente\":\"" ++ fuente ++ "\"}"

def main : IO Unit := do
  let vox : Float := 0.9572 / 5.0     -- Å por voxel de pantalla (enlace del H2O = 5 voxeles)
  IO.println "{"
  IO.println "\"version\":2,"
  IO.println ("\"escala_ladrillo\":" ++ conversiones lP_m ++ ",")
  IO.println "\"escala_ladrillo_estado\":\"decision_del_usuario: el ladrillo es del orden de lP (piso de resolucion); mucho menor que el nucleo y que el electron. El valor exacto del paso no esta fijado: aqui a = lP como cota inferior.\","
  IO.println ("\"escala_alternativa_compton\":" ++ conversiones compton_m ++ ",")
  IO.println "\"escala_alternativa_estado\":\"alternativa NO adoptada: paso con tope c, a = hbar/(m_e c) = 3.86e-13 m, MAYOR que el nucleo; contradice ladrillo << nucleo.\","
  IO.println ("\"lP_m\":" ++ sci lP_m ++ ",")
  IO.println ("\"visualizacion\":{\"voxel_A\":" ++ f vox ++ ",\"voxel_en_celdas_lP\":" ++ sci (vox * A_m / lP_m) ++
    ",\"estado\":\"FACTOR DE VISUALIZACION declarado, no escala fisica: un voxel de pantalla agrupa ~1e24 ladrillos\"},")
  IO.println "\"moleculas\":["
  IO.println (molecula "H2O" "O" "H" 0.9572 104.52 (4, 3, 0) (-4, 3, 0) vox "CRC/NIST (dato de laboratorio); sitios de pantalla de GeometriaEnteros.lean" ++ ",")
  IO.println (molecula "CO2" "C" "O" 1.1600 180.0 (6, 0, 0) (-6, 0, 0) vox "NIST CCCBDB (dato de laboratorio); sitios de pantalla" ++ ",")
  IO.println (molecula "O3" "O" "O" 1.2717 116.78 (-6, -2, 2) (2, -2, -6) vox "NIST CCCBDB (dato de laboratorio); sitios de pantalla de GeometriaEnteros.lean")
  IO.println "]"
  IO.println "}"
