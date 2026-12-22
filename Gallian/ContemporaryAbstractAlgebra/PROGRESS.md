# Gallian — initial pass

Lean was not run locally. Proof scripts remain unverified. Counts measure
records, not sections solved: `implemented` includes new definitions,
`referenced` covers direct aliases, `open` includes incomplete questions,
parts and source gaps. A parent question and lettered parts can both be
open. Open topic tags assist navigation, not substitutes for statements.
The index is not exhaustive for prose, diagrams, displaced labels, subparts
or independent claims in solutions. See the manifest for exact locations
and the issue list for outstanding work. Supplement rows belong to the
last chapter of each block. Imports are collected in the book root.

| Chapter | Module | PDF | Implemented | Referenced | Open |
|---:|---|---:|---:|---:|---:|
| 0 | [Preliminaries](Chapter00/IntegersAndMappings.lean) | 18–41 | 31 | 10 | 70 |
| 1 | [Introduction to groups](Chapter01/SquareSymmetries.lean) | 44–53 | 12 | 2 | 22 |
| 2 | [Groups](Chapter02/OperationsAndCancellation.lean) | 55–71 | 17 | 3 | 59 |
| 3 | [Finite groups and subgroups](Chapter03/SubgroupCriteria.lean) | 72–85 | 14 | 7 | 91 |
| 4 | [Cyclic groups](Chapter04/PowersAndGenerators.lean) | 87–109 | 17 | 0 | 141 |
| 5 | [Permutation groups](Chapter05/CyclesAndParity.lean) | 110–133 | 13 | 4 | 96 |
| 6 | [Isomorphisms](Chapter06/Transport.lean) | 137–151 | 10 | 3 | 60 |
| 7 | [Cosets and Lagrange](Chapter07/IndexAndOrbits.lean) | 153–168 | 10 | 3 | 73 |
| 8 | [External direct products](Chapter08/ProductGroups.lean) | 170–192 | 8 | 1 | 141 |
| 9 | [Normal subgroups and factor groups](Chapter09/Normality.lean) | 193–213 | 11 | 1 | 100 |
| 10 | [Group homomorphisms](Chapter10/KernelsAndImages.lean) | 215–231 | 9 | 2 | 83 |
| 11 | [Finite abelian groups](Chapter11/CyclicFactors.lean) | 233–248 | 4 | 0 | 104 |
| 12 | [Introduction to rings](Chapter12/RingLaws.lean) | 252–262 | 8 | 2 | 68 |
| 13 | [Integral domains](Chapter13/DomainsAndCharacteristic.lean) | 264–275 | 13 | 2 | 88 |
| 14 | [Ideals and factor rings](Chapter14/Ideals.lean) | 277–294 | 9 | 2 | 144 |
| 15 | [Ring homomorphisms](Chapter15/MapsAndFractions.lean) | 295–306 | 14 | 2 | 91 |
| 16 | [Polynomial rings](Chapter16/PolynomialDivision.lean) | 308–318 | 8 | 2 | 55 |
| 17 | [Factorization of polynomials](Chapter17/Irreducibility.lean) | 320–335 | 6 | 3 | 71 |
| 18 | [Divisibility in integral domains](Chapter18/PrimeElements.lean) | 337–357 | 10 | 4 | 83 |
| 19 | [Vector spaces](Chapter19/BasesAndDimension.lean) | 360–366 | 10 | 7 | 31 |
| 20 | [Extension fields](Chapter20/SplittingAndMultiplicity.lean) | 369–383 | 7 | 5 | 54 |
| 21 | [Algebraic extensions](Chapter21/DegreeAndAlgebraicity.lean) | 385–395 | 9 | 5 | 49 |
| 22 | [Finite fields](Chapter22/FiniteFieldStructure.lean) | 397–406 | 6 | 1 | 45 |
| 23 | [Geometric constructions](Chapter23/QuadraticObstructions.lean) | 408–415 | 8 | 0 | 45 |
| 24 | [Sylow theorems](Chapter24/ConjugacyAndSylow.lean) | 418–433 | 16 | 3 | 65 |
| 25 | [Finite simple groups](Chapter25/SimpleGroups.lean) | 435–447 | 6 | 0 | 37 |
| 26 | [Generators and relations](Chapter26/WordsAndPresentations.lean) | 452–465 | 8 | 4 | 43 |
| 27 | [Symmetry groups](Chapter27/Isometries.lean) | 468–474 | 6 | 1 | 27 |
| 28 | [Frieze and crystallographic groups](Chapter28/StripActions.lean) | 476–496 | 12 | 0 | 40 |
| 29 | [Counting with groups](Chapter29/OrbitCounting.lean) | 502–510 | 8 | 2 | 17 |
| 30 | [Cayley digraphs](Chapter30/CayleyDigraphs.lean) | 513–529 | 8 | 0 | 46 |
| 31 | [Algebraic coding theory](Chapter31/LinearCodes.lean) | 533–555 | 16 | 3 | 48 |
| 32 | [Galois theory and radicals](Chapter32/GaloisTheory.lean) | 560–574 | 25 | 3 | 33 |
| 33 | [Cyclotomic extensions](Chapter33/CyclotomicExtensions.lean) | 576–589 | 28 | 1 | 44 |
Total: 397 | 88 | 2264 (implemented, referenced, open).
Next: resolve open entries from chapter 0 and review remaining unlabelled claims.
