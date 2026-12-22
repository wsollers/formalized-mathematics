# Reading the formalization

## I. Incidence before coordinates

`Geometry Point` (PDF 7, §1) selects two families of sets of points.
Membership is incidence, inclusion is containment and intersection is the
common locus. This is the extensional presentation: distinct lines cannot
have the same extension by I.2 and I.7, and distinct planes cannot either by
I.4 and I.7. `Connection` takes the seven laws as local hypotheses, never as
global Lean axioms. “Two points” determining a join means distinct points;
the lines and planes compared in Theorems 1 and 8 must likewise be distinct.
`Set.Subsingleton` includes the empty intersection. The plane conclusion
identifies the entire common locus, not just a line contained in it.

`between A X B` denotes strict collinear betweenness, not closed segment
membership. `HalfRay` uses a direction point on the line other than the
origin. `SameSide` is relative to the ambient line, plane or space in use.
`ParallelThrough` records all incidence conditions; Theorem 8 isolates the
uniqueness clause by fixing a plane and a line in it. The abstract comparison
law `CommonOriginal` applies separately to segments and angles. In
`ArchimedeanStepping` the sequence starts at the original point, index zero.
The maximality condition in the French-edition note is not assumed.
