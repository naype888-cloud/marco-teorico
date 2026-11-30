/-!
# Mejor geometría entera dentro de la caja 15³ (x,y,z ∈ [-7,7]), fuera del core |x|,|y|,|z| ≤ 3

Átomo central en (0,0,0). Dos ligandos en sitios enteros `u`, `v` con máx-norma ≥ 4 (fuera del core
saturante), distintos. Escala de pantalla única: `s` Å por voxel. Costo =
(error relativo de enlace u)² + (error relativo de enlace v)² + (error de ángulo en rad)².
`lean --run GeometriaEnteros.lean`
-/

def pi : Float := 3.14159265358979323846

structure Cand where
  u : Int × Int × Int
  v : Int × Int × Int
  cost : Float
  lu : Float
  lv : Float
  ang : Float
  deriving Inhabited

def norm3 (p : Int × Int × Int) : Float :=
  let x := Float.ofInt p.1; let y := Float.ofInt p.2.1; let z := Float.ofInt p.2.2
  Float.sqrt (x*x + y*y + z*z)

def maxn (p : Int × Int × Int) : Nat := max (max p.1.natAbs p.2.1.natAbs) p.2.2.natAbs

def sites : Array (Int × Int × Int) := Id.run do
  let mut a := #[]
  for x in [0:15] do
    for y in [0:15] do
      for z in [0:15] do
        let p : Int × Int × Int := (Int.ofNat x - 7, Int.ofNat y - 7, Int.ofNat z - 7)
        if maxn p ≥ 4 then a := a.push p
  return a

def angleDeg (p q : Int × Int × Int) : Float :=
  let dot := Float.ofInt (p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2)
  Float.acos (dot / (norm3 p * norm3 q)) * 180 / pi

def best (L angTarget : Float) (top : Nat) : Array Cand := Id.run do
  let mut res : Array Cand := #[]
  let n := sites.size
  for i in [0:n] do
    let u := sites[i]!
    let lu := norm3 u
    if lu < L * 0.7 || lu > L * 1.3 then continue
    for j in [i+1:n] do
      let v := sites[j]!
      let lv := norm3 v
      if lv < L * 0.7 || lv > L * 1.3 then continue
      let a := angleDeg u v
      let da := (a - angTarget) * pi / 180
      let c := ((lu - L)/L)*((lu - L)/L) + ((lv - L)/L)*((lv - L)/L) + da*da
      if res.size < top || c < res[res.size - 1]!.cost then
        let cand : Cand := { u := u, v := v, cost := c, lu := lu, lv := lv, ang := a }
        res := (res.push cand).qsort (fun x y => x.cost < y.cost)
        if res.size > top then res := res.pop
  return res

def reporta (name : String) (L ang : Float) : IO Unit := do
  IO.println s!"== {name}: enlace objetivo {L} voxeles, ángulo objetivo {ang}°"
  for c in best L ang 3 do
    IO.println s!"   u={c.u} v={c.v}  |u|={c.lu} |v|={c.lv} ángulo={c.ang}  costo={c.cost}"

/-- Geometría plana simétrica: ligandos en (±x, y, 0), central en el origen. -/
def planar (name : String) (L ang : Float) : IO Unit := do
  IO.println s!"-- {name} plano simétrico (±x, y, 0):"
  let mut res : Array (Float × Int × Int × Float × Float) := #[]
  for x in [1:8] do
    for y in [1:8] do
      let xi : Int := Int.ofNat x
      let yi : Int := Int.ofNat y
      if max x y ≥ 4 then
        let l := Float.sqrt (Float.ofInt (xi*xi + yi*yi))
        let a := 2 * Float.atan (Float.ofInt xi / Float.ofInt yi) * 180 / pi
        let da := (a - ang) * pi / 180
        let c := 2 * ((l - L)/L) * ((l - L)/L) + da*da
        res := res.push (c, xi, yi, l, a)
  let r := res.qsort (fun a b => a.1 < b.1)
  for t in r.toList.take 3 do
    IO.println s!"   (±{t.2.1}, {t.2.2.1}, 0)  enlace={t.2.2.2.1} voxeles  ángulo={t.2.2.2.2}°  costo={t.1}"

def main : IO Unit := do
  let s : Float := 0.9572 / 5.0     -- Å por voxel, fijado por H2O (enlace = 5 voxeles)
  IO.println s!"escala de pantalla: 1 voxel = {s} Å"
  reporta "H2O" (0.9572 / s) 104.52
  reporta "CO2" (1.1600 / s) 180.0
  reporta "O3" (1.2717 / s) 116.78
  planar "H2O" (0.9572 / s) 104.52
  planar "O3" (1.2717 / s) 116.78
