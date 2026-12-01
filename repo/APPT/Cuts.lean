import APPT.Geometry

namespace APPT
set_option maxRecDepth 10000
def products (v : List Int) (head : Bool) : List Int :=
  (List.range 4).flatMap fun i =>
    ((List.range 4).filter fun j => if head then i<j else i≤j).map fun j => v[i]! * v[j]!
private def insertAsc (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertAsc x ys
def cutPrefix (v : List Int) (i : Fin 16) : Int :=
  let H := ((products v true).foldr insertAsc []).reverse.map fun a => -a
  let B := (products v false).foldr insertAsc []
  ((H++B).take (i.val+1)).sum
def basis (i : Fin 16) (k : Fin 16) : Int := if i=k then 1 else 0

/-- The coefficients used in cone_complete are exactly the prefix sums
of the signed, sorted Schmidt products for the four announced vectors. -/
theorem four_vectors : ∀ i : Fin 16,
    L0 (basis i)=cutPrefix [1,1,0,0] i ∧ L1 (basis i)=cutPrefix [1,1,1,1] i ∧
    L2 (basis i)=cutPrefix [9,9,2,0] i ∧ L3 (basis i)=cutPrefix [11,9,6,1] i := by decide
end APPT
