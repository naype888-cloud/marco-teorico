/-!
# Lado de la caja por elemento, según la regla de crecimiento (escenarios, NO decisión)

El usuario (11-04): (5,5,5) es un PUNTO cartesiano, no una caja: la correlación de 1 electrón con núcleo llega a las coordenadas {4,5} por eje (capa fuera del core |x|≤3), así que el universo de H es ±5 = 11×11×11;
cada electrón más exige más caja. Aquí, `d(Z) = 11 + k (Z − 1)` por eje, con `k` = incremento por electrón
adicional. `k = 1`: +1 por eje y electrón; `k = 2`: +2 (una capa a cada lado, conserva la paridad impar
y el núcleo en (0,0,0)). La regla real la fija el usuario. `lean --run CajaPorElemento.lean`
-/

def d (k z : Nat) : Nat := 11 + k * (z - 1)

def fila (z : Nat) (nombre : String) : IO Unit := do
  IO.println s!"{nombre} (Z={z}):  k=1 → d={d 1 z}, sitios={(d 1 z)^3}   |   k=2 → d={d 2 z}, sitios={(d 2 z)^3}"

def simbolos : Array String := #[
  "H","He","Li","Be","B","C","N","O","F","Ne","Na","Mg","Al","Si","P","S","Cl","Ar","K","Ca",
  "Sc","Ti","V","Cr","Mn","Fe","Co","Ni","Cu","Zn","Ga","Ge","As","Se","Br","Kr","Rb","Sr","Y","Zr",
  "Nb","Mo","Tc","Ru","Rh","Pd","Ag","Cd","In","Sn","Sb","Te","I","Xe","Cs","Ba","La","Ce","Pr","Nd",
  "Pm","Sm","Eu","Gd","Tb","Dy","Ho","Er","Tm","Yb","Lu","Hf","Ta","W","Re","Os","Ir","Pt","Au","Hg",
  "Tl","Pb","Bi","Po","At","Rn","Fr","Ra","Ac","Th","Pa","U","Np","Pu","Am","Cm","Bk","Cf","Es","Fm",
  "Md","No","Lr","Rf","Db","Sg","Bh","Hs","Mt","Ds","Rg","Cn","Nh","Fl","Mc","Lv","Ts","Og"]

def esc (k z : Nat) : String :=
  "{\"Nx\":" ++ toString (d k z) ++ ",\"Ny\":" ++ toString (d k z) ++ ",\"Nz\":" ++ toString (d k z) ++ ",\"d\":" ++ toString (d k z) ++ ",\"sitios\":" ++ toString ((d k z)^3) ++
  ",\"libres\":" ++ toString ((d k z)^3 - 343) ++ ",\"paridad_impar\":" ++ (if (d k z) % 2 == 1 then "true" else "false") ++ "}"

def main : IO Unit := do
  IO.println "{\"estado\":\"ESCENARIOS, no decision: d(Z) = 11 + k (Z-1) por eje (H=11: ±5, punto (5,5,5) segun el usuario 11-04); la regla de crecimiento k la fija el usuario. k=1: +1 por eje y electron; k=2: +2 (conserva paridad impar y el nucleo en (0,0,0)). El universo es Nx×Ny×Nz con ejes independientes (usuario 11-04); estos escenarios son el caso simétrico Nx=Ny=Nz=d, cota inferior por eje M_i>=5 (N_i>=11). libres = d^3 - 343 (core saturante = 343 sitios, 7x7x7, |x|,|y|,|z|<=3; decision 11-04).\","
  IO.println "\"elementos\":["
  let n := simbolos.size
  for i in [0:n] do
    let z := i + 1
    IO.println ("{\"Z\":" ++ toString z ++ ",\"simbolo\":\"" ++ simbolos[i]! ++ "\",\"electrones\":" ++ toString z ++
      ",\"k1\":" ++ esc 1 z ++ ",\"k2\":" ++ esc 2 z ++ "}" ++ (if i + 1 < n then "," else ""))
  IO.println "]}"
