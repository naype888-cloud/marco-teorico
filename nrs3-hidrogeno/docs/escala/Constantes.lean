/-! Universo Nx×Ny×Nz (lados impares 2M+1, núcleo en (0,0,0), rango ±Mx,±My,±Mz) de ladrillos NRS³ 1×1×1.
Core saturante = 343 sitios (7×7×7: |x|,|y|,|z| ≤ 3, todos los boxes que no superan (4,4,4)), decisión del usuario 11-04 (reemplaza el 27 del 11-03); singularidad del núcleo atómico donde satura la cota de Robertson; exige cada M ≥ 3. Como `cubeG dx dy dz` de Caja.lean: lados independientes.
`lean --run Constantes.lean [NxNyNz ...] > constantes.json`  (ej. 15x15x15 11x11x21; sin argumentos: cubos N=5,7,..,31). -/
def enCore (p : Int × Int × Int) : Bool := p.1.natAbs ≤ 3 && p.2.1.natAbs ≤ 3 && p.2.2.natAbs ≤ 3

def fila (nx ny nz : Nat) : String := Id.run do
  let (mx, my, mz) : Int × Int × Int := (Int.ofNat (nx/2), Int.ofNat (ny/2), Int.ofNat (nz/2))
  let mut tot := 0
  let mut core := 0
  for x in [0:nx] do
    for y in [0:ny] do
      for z in [0:nz] do
        tot := tot + 1
        if enCore (Int.ofNat x - mx, Int.ofNat y - my, Int.ofNat z - mz) then core := core + 1
  return s!"\{\"Nx\": {nx}, \"Ny\": {ny}, \"Nz\": {nz}, \"cubico\": {nx == ny && ny == nz}, \"sitios_totales\": {tot}, \"core_343\": {core}, \"libres\": {tot - core}}"

def parse (s : String) : Option (Nat × Nat × Nat) :=
  match (s.splitOn "x").filterMap String.toNat? with
  | [a, b, c] => some (a, b, c)
  | [a] => some (a, a, a)
  | _ => none

def main (args : List String) : IO Unit := do
  let ds := if args.isEmpty then (List.range 13).map (fun i => (7+2*i, 7+2*i, 7+2*i)) else args.filterMap parse
  for (a, b, c) in ds do
    if a % 2 == 0 || b % 2 == 0 || c % 2 == 0 || a < 7 || b < 7 || c < 7 then
      throw (IO.userError s!"{a}x{b}x{c}: lados impares >= 7 (el core 7³ = 343 debe caber; núcleo centrado)")
  IO.println s!"\{\"nota\": \"universo Nx×Ny×Nz = 2M+1 por eje; core saturante 343 sitios (7x7x7, |x|,|y|,|z|<=3); libres = Nx*Ny*Nz - 343; ladrillo NRS3 = 1x1x1\", \"cajas\": ["
  IO.println (",\n".intercalate (ds.map (fun (a, b, c) => fila a b c)))
  IO.println "]}"
