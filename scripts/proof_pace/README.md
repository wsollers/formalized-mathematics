# Paced proof work

Use Python 3.11 or newer and Git. Run commands from the checkout that
coordinates the work. The timer manages reservations and cooldowns. It
does not start agents, run Lean, commit files or push changes.

## Configuration

Run `python scripts/proof_pace/pace.py status` to initialize the local ledger
and view each author's earliest start. The [defaults](settings.json) apply
unless a local `.lake/proof-pace/settings.json` exists. To customize one
workstation, copy the defaults there and edit the copy. Preserve any existing
local settings, ledger and build caches.

| Setting | Default | Effect |
| --- | ---: | --- |
| `wait_minutes` | 60 | Minimum time between finishing a proof and starting another for that author |
| `defer_after_minutes` | 15 | Time the timer asks the agent to allow for an unsuccessful attempt |
| `batch_proofs` | 20 | Maximum combined number of completed and active records before publication |
| `paused` | false | When true, prevent new reservations while allowing existing proofs to finish |

Starts are spaced by at least the configured wait divided by the number of
authors. Three authors with a 60-minute wait start at least 20 minutes apart.
Waiting processes reread the settings at most ten seconds apart. SQLite
transactions serialize reservations across processes on this workstation.

## Author checkouts

Keep independent clones under `.lake/` in the coordinating checkout.
The author and book mappings are in [pace.py](pace.py).

| Directory | Role |
| --- | --- |
| `lebl-dev` | Four Lebl books |
| `zorich2-dev` | Zorich I and II |
| `tao-dev` | Tao II |
| `batch-dev` | Integrate completed commits on main |
| `verify-main` | Clean verification of origin/main |

Reserve one source record before beginning work. Replace the example label
with the book and source ID under review.

```sh
python scripts/proof_pace/pace.py wait Lebl "BasicAnalysis2 source_id"
```

Wait for `START`. The `start` command checks once instead of sleeping.
If the batch is reserved or ready, or the timer is paused, the command
exits with status 2. Check for an existing worker before resuming an
interrupted reservation. The ledger persists across restarts.

Follow the [source and proof requirements](../../CLOSE_OPEN_RECORDS_PROMPT.md)
and the agreed build and publication policy. For the paced workflow,
verify the proof locally, pull main before committing, and commit only
one book's work. Run `finish` with the author clone's current commit.
For an unsuccessful attempt, keep the issue open and use `defer` with
the specific obstacle and next step. The timer records deferrals on request.

```sh
python scripts/proof_pace/pace.py finish Lebl FULL_COMMIT_SHA
python scripts/proof_pace/pace.py defer Lebl "Describe the missing step here"
```

These are alternative endings for a reservation. The finish check examines
the commit's scope and screens for newly introduced textbook imports and
qualified names. It cannot establish proof correctness or independence
through every transitive import.

## Integration and verification

Use `python scripts/proof_pace/audit.py .lake/batch-dev` to list direct
cross-book imports in `.lake/proof-pace/imports.md`. Without a path the
script audits the coordinating checkout.

Integrate the separate commits on current main. Verify the combined build
and source checks, then pull again and push a fast-forward. Preserve the
original author commits until verification finishes. With a current
`origin/main` in `batch-dev`, check the final proof commit of the batch.

```sh
python scripts/proof_pace/published.py FULL_BATCH_SHA
python scripts/proof_pace/published.py FULL_BATCH_SHA --apply
```

The first command compares stable Git patch IDs with the unpublished
records. The second repeats the check and marks the batch published
without resetting the timers. Keep unrelated commits outside the batch.
Verify the published SHA with GitHub Actions and keep failures by SHA.

## Optional activity comparison

Record the time a setting changed, including the UTC offset. After the
observation period, compare proof completions with the preceding window.
For example, replace the timestamp below with the actual start time.

```sh
python scripts/proof_pace/measure.py --start 2026-01-01T12:00:00+00:00 --hours 24
```

By default this command reads only the local ledger. Optionally pass
`--session PATH` once for each local Codex JSONL log to include usage
counters. It reads the specified logs locally and prints a Markdown
report. Keep logs and measurements outside Git. Missing readings and
quota resets can prevent a projection. The weekly meter includes other
tasks and devices. Session token counts alone cannot establish the cost
of a particular project.

Run `python scripts/proof_pace/test_pace.py` and
`python scripts/proof_pace/test_measure.py` for isolated tests.
