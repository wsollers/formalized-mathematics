"""Locate Kaplansky source candidates; never promote retrieval to source review.

Input: external Librarian JSON from read_kaplansky.py. Output contains metadata,
not extracted book text. Curated reviews and additions survive regeneration.
"""
import argparse
from collections import Counter
import hashlib
import html
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Kaplansky/SetTheoryAndMetricSpaces/coverage"
SOURCE_ID = "SRC-000402"
SOURCE_SHA = "ed6b85f0e33430dd1d68644a4020fff532a00290f6efd4f7d033499851155bd1"
PREFIX = "Kaplansky.SetTheoryAndMetricSpaces"
# Body headings, including starts halfway through an exercise page. The
# Librarian contents offsets for 1.1, 1.2, 1.4, and 3.4 are not authoritative.
SECTIONS = [
    (15, 5, "1.1"), (18, 3, "1.2"), (23, 20, "1.3"),
    (28, 38, "1.4"), (33, 3, "1.5"), (35, 11, "2.1"),
    (41, 41, "2.2"), (45, 32, "2.3"), (54, 21, "2.4"),
    (55, 33, "2.5"), (58, 6, "2.6"), (63, 6, "3.1"),
    (69, 18, "3.2"), (72, 29, "3.3"), (78, 39, "3.4"),
    (81, 6, "4.1"), (85, 42, "4.2"), (89, 3, "4.3"),
    (94, 3, "4.4"), (98, 6, "5.1"), (108, 26, "5.2"),
    (112, 24, "5.3"), (120, 5, "6.1"), (122, 12, "6.2"),
    (125, 9, "6.3"), (131, 1, "A1"), (136, 1, "A2"), (141, 1, "A3"),
]

# Proposed aliases describe the located statements, not completed Lean proofs.
THEOREM_ALIASES = """
CountableUnionOfCountableSetsIsCountable
IntegersAreCountable
RationalNumbersAreCountable
AlgebraicNumbersAreCountable
RealNumbersAreUncountable
NoSurjectionOntoPowerSet
CantorSchroederBernstein
IntermediateSubsetIsEquinumerous
CardinalComparisonIsPartialOrder
SetsAreComparableByInjection
CardinalNumbersAreLinearlyOrdered
InfiniteSetPartitionsIntoCountablyInfiniteSets
InfiniteSetSplitsIntoTwoEquinumerousParts
InfiniteCardinalAbsorbsSmallerSum
InfiniteCardinalSquareEqualsItself
InfiniteCardinalAbsorbsNonzeroSmallerProduct
WellOrderingIffNoInfiniteDescent
IdealIsWholeOrInitialSegment
WellOrderedSegmentsImplyWellOrdering
NoOrderIsomorphismWithProperInitialSegment
WellOrdersAreComparableByInitialSegments
EverySetCanBeWellOrdered
SetsOfCardinalsAreWellOrdered
OrdinalsBelowAnOrdinalHaveItsOrderType
SetsOfOrdinalsAreWellOrdered
ReverseTriangleInequality
OpenBallsAreOpen
ArbitraryUnionsOfOpenSetsAreOpen
FiniteIntersectionsOfOpenSetsAreOpen
OpenIffUnionOfOpenBalls
OpenIffContainsNeighborhoodAtEachPoint
SequentialApproachIffEveryBallMeetsSet
ClosedIffComplementOpen
ArbitraryIntersectionsOfClosedSetsAreClosed
FiniteUnionsOfClosedSetsAreClosed
ClosureNeighborhoodAndSequenceCharacterizations
DistancePreservesSequenceLimits
ContinuityAtPointIffNeighborhoodCriterion
ContinuityAtPointIffSequentialContinuity
ContinuityIffOpenAndClosedPreimageCriteria
ContinuousEqualizerIsClosed
ContinuousMapsAgreeingOnDenseSetAreEqual
ConvergentSequencesAreCauchy
CauchySequenceWithConvergentSubsequenceConverges
CauchySequenceHasBoundedRange
DistinctSequenceInChainHasMonotoneSubsequence
RealNumbersAreComplete
ClosedSubsetOfCompleteSpaceIsComplete
CompleteSubspaceIsClosed
CompletenessIffShrinkingClosedIntersectionProperty
UniformContinuityPreservesCauchySequences
UniformlyContinuousMapExtendsFromDenseSubspace
CompletionsAreIsometricOverOriginalSpace
UniformLimitOfContinuousFunctionsIsContinuous
BoundedContinuousFunctionSpaceIsComplete
DistanceDifferenceEmbeddingIsIsometric
EveryMetricSpaceHasCompletion
RationalBallsAtDenseCentersFormBase
SeparabilityCountableBaseAndLindelofEquivalence
SeparableMetricSpaceHasCardinalityAtMostContinuum
AllButCountablyManyPointsAreCondensationPoints
UncountablePolishSpaceHasContinuumCardinality
ClosurePointOutsideRangeIsSubsequenceLimit
SequentialCompactnessIffLimitPointCompactness
ClosedRealIntervalsAreCompact
ClosedSubsetOfCompactSpaceIsCompact
CompactMetricSpaceIsComplete
CompactSpaceHasFiniteAttainedDiameter
ContinuousRealFunctionAttainsBoundsOnCompactSpace
CompactMetricSpaceIsSeparable
CompactnessIffNestedClosedIntersectionProperty
CompactnessOpenCoverAndFiniteIntersectionEquivalence
ContinuousMapOnCompactSpaceIsUniformlyContinuous
PrecompactnessCharacterizations
CompactOpenCoverHasLebesgueNumber
ProductMetricSpaceProperties
ContractionHasUniqueFixedPoint
NowhereDenseSetAvoidsBallInNonemptyOpenSet
CompleteMetricSpaceIsSecondCategory
""".split()


def normalized(text):
    return html.unescape(text).replace("\\*", "").replace("*", "").lstrip("# ").strip()


def location(page, line):
    n = page["pdf_page"]
    return {"source_id": SOURCE_ID, "pdf_page": n,
            "printed_page": str(n - 14), "line_start": line}


def section_at(pdf, line):
    return next(s for p, l, s in reversed(SECTIONS) if (p, l) <= (pdf, line))


def generate(source, reviews=None, additions=None, page_reviews=None, exclusions=None):
    if source["source_id"] != SOURCE_ID or source["book"]["sha256"] != SOURCE_SHA:
        raise ValueError("Wrong source identity")
    if [p["pdf_page"] for p in source["pages"]] != list(range(1, 155)):
        raise ValueError("Expected all 154 pages")
    reviews, additions, page_reviews = reviews or {}, additions or [], page_reviews or {}
    rows = []
    exercise_section = None
    for page in source["pages"][14:146]:
        pdf = page["pdf_page"]
        if pdf in (129, 130):
            continue  # appendix divider; retained in page audit
        for raw in page["text"].splitlines():
            number, body = raw.split("|", 1)
            line, body = int(number), normalized(body)
            if (pdf, line) < (15, 5):
                continue
            section = section_at(pdf, line)
            if exercise_section != section:
                exercise_section = None
            if body == "EXERCISES":
                exercise_section = section
                continue
            original, original_number, alias, kind = None, None, None, None
            match = re.match(r"(THEOREM|LEMMA)\s+(\d+)\.", body)
            if match:
                kind, original_number = match[1].lower(), int(match[2])
                original = f"{kind.title()} {original_number}"
                identifier = f"{kind}-{original_number}"
                declaration = f"{kind}_{original_number}"
                if kind == "theorem":
                    alias = THEOREM_ALIASES[original_number - 1]
                else:
                    alias = {1: "NoEverywhereImmediateSuccessorMap", 2: "NoEverywhereStrictlyIncreasingSelfMap"}[original_number]
            elif re.match(r"DEFINITIONS?\b", body):
                kind = "definition"
            elif re.match(r"THEOREM\.", body):
                kind = "theorem"
            elif re.match(r"(?:ZORN[’']S LEMMA|THE AXIOM OF CHOICE)[.:]", body):
                kind = "principle"
            elif exercise_section and re.match(r"\d+\.(?:\\?\*|\s)", body):
                kind = "exercise"
                original_number = int(re.match(r"\d+", body)[0])
                original = f"Exercise {original_number}"
                identifier = f"{section}.exercise-{original_number}"
                declaration = f"exercise_{original_number}"
            elif re.search(r"\b(?:define|defined|called|we say|we write|denote|notation|if and only if)\b", body, re.I):
                kind = "prose-candidate"
            if kind is None:
                continue
            if original is None:
                identifier = f"{section}.{kind}.P{pdf:03}L{line:03}"
                declaration = f"{kind.replace('-', '_')}_P{pdf:03}L{line:03}"
            namespace = PREFIX + "." + (f"Section{section.replace('.', '_')}" if not section.startswith("A") else f"Appendix{section[1:]}")
            row = {"id": identifier, "kind": kind, "original_identifier": original,
                   "original_number": original_number, "section": section,
                   "source": location(page, line), "lean_declaration": namespace + "." + declaration,
                   "readable_alias": namespace + "." + alias if alias else None,
                   "dependencies": None, "status": "located", "source_review": "pending",
                   "lean_file": None}
            rows.append(row)
    rows.extend(additions)
    exclusions = exclusions or {}
    generated_ids = {r["id"] for r in rows}
    if exclusions.keys() - generated_ids:
        raise ValueError(f"Orphaned exclusions: {exclusions.keys() - generated_ids}")
    if any(not reason.strip() for reason in exclusions.values()):
        raise ValueError("Every excluded candidate requires an audit reason")
    if exclusions.keys() & reviews.keys():
        raise ValueError("A reviewed item cannot also be excluded")
    rows = [r for r in rows if r["id"] not in exclusions]
    counts = Counter(r["id"] for r in rows)
    if any(n != 1 for n in counts.values()):
        raise ValueError(f"Duplicate IDs: {[k for k,v in counts.items() if v != 1]}")
    expected = {f"theorem-{i}" for i in range(1, 80)} | {"lemma-1", "lemma-2"}
    found = {r["id"] for r in rows if r["kind"] in ("theorem", "lemma") and r["original_number"] is not None}
    if found != expected:
        raise ValueError(f"Heading mismatch: missing {expected-found}, extra {found-expected}")
    if reviews.keys() - counts.keys():
        raise ValueError(f"Orphaned reviews: {reviews.keys()-counts.keys()}")
    for row in rows:
        row.update(reviews.get(row["id"], {}))
        row.setdefault("mathlib_reference", None)
    inventory_complete = (
        all(page_reviews.get(str(p["pdf_page"])) == "complete" for p in source["pages"])
        and all(r.get("source_review") in ("text-reviewed", "image-reviewed")
                and r["kind"] != "prose-candidate" and r["status"] != "located" for r in rows)
    )
    roman = ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii", "xiii", "xiv"]
    return {"schema_version": 1, "source_id": SOURCE_ID, "source_sha256": SOURCE_SHA,
            "pdf_pages": 154, "numbered_heading_inventory_complete": True,
            "full_source_inventory_complete": inventory_complete,
            "note": ("All pages and mathematical items audited; proof completion is recorded separately."
                     if inventory_complete else
                     "Candidate locations only; prose detection is not exhaustive, and exercise subparts need review."),
            "items": rows, "excluded_candidates": exclusions, "supporting_declarations": [],
            "pages": [{"pdf_page": p["pdf_page"],
                       "printed_page": roman[p["pdf_page"]-1] if p["pdf_page"] <= 14 else str(p["pdf_page"]-14),
                       "librarian_printed_page": p["printed_page"],
                       "librarian_text_sha256": hashlib.sha256(p["text"].encode()).hexdigest(),
                       "unnumbered_review": page_reviews.get(str(p["pdf_page"]), "pending")}
                      for p in source["pages"]]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    def read(name, default):
        path = DEST / name
        return json.loads(path.read_text(encoding="utf-8")) if path.exists() else default
    manifest = generate(json.loads(args.source.read_text(encoding="utf-8")),
                        read("reviews.json", {}), read("additions.json", []), read("page_reviews.json", {}),
                        read("exclusions.json", {}))
    manifest["supporting_declarations"] = read("supporting.json", [])
    DEST.mkdir(parents=True, exist_ok=True)
    (DEST / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(dict(Counter(i["kind"] for i in manifest["items"])), sort_keys=True))


if __name__ == "__main__":
    main()
