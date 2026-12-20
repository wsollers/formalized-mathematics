# Representation

Declarations live in `Kinsey.TopologyOfSurfaces.Chapter01`. A source ID and
its direct readable abbreviation denote the same declaration. Helpers, proofs
of intermediate facts and imported Mathlib files are not separate book items.

## Chapter 1

* Indexed Euclidean point families use `Congruent` and `Similar`. Triangle
  area uses two lengths and the sine of the included angle. For whole sets
  the metric measures are Hausdorff measures (dimensions 1, 2, 3 include
  length, area, volume). The three-point curvature is unsigned Menger
  curvature, with the usual nonzero sides understood geometrically. No
  differentiability of arbitrary pictured shapes is assumed.
* `Equivalence` is used directly. `definition_1_2 X Y` means
  `Nonempty (X ≃ₜ Y)`; `definition_1_2_maps` unpacks both continuous maps.
  A family of spaces can be indexed by any type. A deformation of a compact
  figure in a Hausdorff ambient space is interpreted as a continuous family
  of embeddings, not an arbitrary homotopy. A genuine cut disconnecting a
  connected piece cannot be a continuous surjection.
* Planar models use `ℂ` or two real coordinates. Segments are nondegenerate,
  angular rays are graphs in bisector coordinates, arcs are injective interval
  traces and simple closed outlines are injective circle traces. This includes
  concave simple polygonal loops, not self-crossings. The convex-body argument
  also transports the filled regions. A slit has two separate banks, not just
  a deleted point. Radius and angle give interval factors for a cut annulus;
  the intact angular factor is `Circle`. The two-loop space uses the union
  of the two coordinate circles through `(1,1)`.
* A single handle and the remaining body are two cylinder charts meeting
  precisely on their end sections. `figure_1_2` compares their gluing with
  the two arcs of a circle times a section: take `Disc` for the solid or
  `Circle` for its skin. This is an intrinsic homeomorphism, not a claim
  about a particular motion in ambient space.
* The exercise uses ideal centerline strokes, not sets of filled pixels.
  `Drawing.Point` has a real line per open edge. Its two ends tend to their
  attached vertices; a loop contributes two incidences. Ordinary bends and
  subdivisions are suppressed. `BranchesAt` counts the arms of arbitrarily
  small punctured open neighborhoods. A connected arm of a smaller such
  neighborhood cannot meet two different arms of a larger one. This gives
  invariance under **arbitrary homeomorphisms**, not only graph isomorphisms.
  Counts at degrees 1, 3 and 4 distinguish the ten reduced graphs here;
  they are not proposed as complete invariants for general graphs.
* `Glyph.outline` records the tracing choices. In particular K has one
  four-way join; R has two distinct joins; Q crosses its loop; 1 has a foot;
  3 has a short middle branch; 4 closes and crosses; 8 has a common central
  vertex. A font with a smooth 3 instead gives an arc; a K with separate
  forks gives the H type. The exercise has no lettered subparts.
* `Globe` is the unit sphere in real three-space in coordinates `(z,t)`
  with squared radius `Complex.normSq z + t²`. The product topology suffices;
  the product sup norm is **not** its defining radius. A tangent field has
  zero Euclidean radial component. The sphere proof compares two explicit
  tangent frames by lifting a nonvanishing complex function through `exp`.
  At the equator their transition would give a continuous logarithm of the
  square map. The wind and temperature assertions apply to continuous spatial
  fields at each fixed time; no time regularity is needed.
* For the head example the disk-field formulation is the one indicated by
  the later application, printed pp. 202–203: either a zero occurs or both
  radial directions occur on the rim. In particular a field that never points
  inwards at the rim must vanish. This models directions, not physiology.
* `Encloses` concerns an embedded subset: its complement separates and has
  a component with compact closure. Both flags are classical indicators,
  not algorithms for arbitrary spaces. The cavity flag is invariant under
  homeomorphisms of ambient pairs, not asserted to be intrinsic to arbitrary
  abstract subspaces.
