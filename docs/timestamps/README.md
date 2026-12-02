# Timestamps

Each `.txt` file records a commit and tree hash of this repository; the matching `.ots` file is an
[OpenTimestamps](https://opentimestamps.org) proof that the `.txt` existed at that time, anchored
in the Bitcoin blockchain within a few hours of stamping.

Verify: `ots upgrade <file>.ots` (once, to fetch the Bitcoin attestation), then
`ots verify <file>.ots`. Then check that the commit hash in the `.txt` is in this repository's
history (`git cat-file -t <hash>`).
