/-
Points of the coordinate plane over a commutative ring, and squared distance.

Builds on `Algebra/CommRing.lean`.
-/
import FromScratch.Algebra.CommRing

namespace FromScratch

/-- A point of the plane, or equally the vector from the origin to it. -/
structure Point (R : Type) where
  x : R
  y : R

/-- `A - B` is the vector from `B` to `A`. -/
instance {R : Type} [CommRing R] : Sub (Point R) := ⟨fun A B => ⟨A.x - B.x, A.y - B.y⟩⟩

def dot {R : Type} [CommRing R] (u v : Point R) : R := u.x * v.x + u.y * v.y

/-- The square of the distance between two points. -/
def distSq {R : Type} [CommRing R] (A B : Point R) : R := dot (A - B) (A - B)

end FromScratch
