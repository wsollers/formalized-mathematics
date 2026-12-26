import json
import tempfile
from pathlib import Path
from unittest import mock

import pace

cfg = {"wait_minutes": 10, "defer_after_minutes": 15, "batch_proofs": 20, "paused": False}
with tempfile.TemporaryDirectory() as d:
    pace.HOME = Path(d)

    def save():
        (pace.HOME / "settings.json").write_text(json.dumps(cfg))

    save()
    db = pace.connect()

    def act(t, *args):
        with mock.patch.object(pace.time, "time", return_value=1800000000 + t):
            return pace.run(db, *args)

    assert act(0, "start", "Lebl", "first") == 0
    assert act(1, "start", "Zorich", "second") == 199
    assert act(200, "start", "Tao", "third") == 200
    assert act(200, "start", "Zorich", "second") == 0
    assert act(200, "start", "Tao", "third") == 200
    assert act(400, "start", "Tao", "third") == 0
    with mock.patch.object(pace, "check_commit", return_value="abcdef1234"):
        assert act(515, "finish", "Lebl", "test") == 0
    assert act(516, "start", "Lebl", "next") == 599
    cfg["wait_minutes"] = 60
    save()
    assert act(516, "start", "Lebl", "next") == 3599
    assert pace.seconds(db, cfg, "Tao", 1800000516) == 1084
    cfg["wait_minutes"] = 12
    save()
    assert act(516, "start", "Lebl", "next") == 719
    cfg["wait_minutes"] = 2
    save()
    assert act(516, "start", "Lebl", "next") == 119
    cfg["paused"] = True
    save()
    assert act(635, "start", "Lebl", "next") == -1
    cfg["paused"] = False
    save()
    assert act(635, "start", "Lebl", "next") == 0
    assert act(640, "defer", "Lebl", "follow-up") == 0
    cfg["batch_proofs"] = 1
    save()
    assert act(1400, "start", "Lebl", "next") == -1
    db.close()
    print(
        "Verified timer changes, pause, staggering, batch limit and deferral with simulated time."
    )
for check, example in (
    (pace.check_imports, "import Zorich.MathematicalAnalysis1.Chapter07.Compact"),
    (pace.check_added_names, "+open MathematicalAnalysis1.Chapter07"),
    (pace.check_added_names, "+  exact Tao.Analysis2.Chapter01.test"),
):
    try:
        check(example, "Zorich.MathematicalAnalysis2", "probe")
    except ValueError:
        pass
    else:
        raise AssertionError(example)
print("Verified book boundaries.")
legacy = "import Tao.Analysis1.Chapter09.Compactness\ntheorem old : True := by\n  exact Tao.Analysis1.Chapter09.a\n"
pace.check_revision(legacy, legacy.replace("exact", "apply"), "Tao.Analysis2", "probe")
pace.check_revision(legacy, "theorem old : True := by trivial", "Tao.Analysis2", "probe")
for text in (
    legacy + "import Tao.Analysis1.Chapter01.Sets",
    legacy.replace("old", "new"),
    legacy.replace("Chapter09.a", "Chapter09.b"),
    legacy + "  exact Tao.Analysis1.Chapter09.a",
):
    try:
        pace.check_revision(legacy, text, "Tao.Analysis2", "probe")
    except ValueError:
        pass
    else:
        raise AssertionError(text)
print("Verified old dependencies cannot spread to a new declaration or be increased.")
prefix = "abbrev Earlier := True\n"
middle = "theorem moved : True := by trivial\n"
opening = "open BasicAnalysis2.Chapter11 in\n"
following = "theorem following : True := by trivial\n"
book = "Lebl.GuideToCultivatingComplexAnalysis"
original = prefix + middle + opening + following
pace.check_revision(original, prefix + opening + following, book, "probe")
for changed in (
    prefix + opening + middle + following,
    prefix + opening + following.replace("following", "other"),
    prefix + opening.replace("Chapter11", "Chapter12") + following,
    prefix + opening + following + "  exact BasicAnalysis2.Chapter11\n",
):
    try:
        pace.check_revision(original, changed, book, "probe")
    except ValueError:
        pass
    else:
        raise AssertionError(changed)
print("Verified scoped open directives stay with their own declarations.")
