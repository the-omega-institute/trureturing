# Experimental materials

Experimental programs, datasets and their accompanying reports live in the private [trureturing-experiments repository](https://github.com/the-omega-institute/trureturing-experiments).

Clone it beside this repository:

```sh
git clone https://github.com/the-omega-institute/trureturing-experiments.git ../trureturing-experiments
```

Run experiment commands from that checkout. Original paths under `docs/reports/` and `experiments/` are preserved there. This directory contains the third-party licenses and notices required by source files in the main repository.

Repository admission rejects experimental materials under `experiments/`, `Evidence/D5/experiments/` and `docs/reports/`, including files explicitly added to FILEMAP. Only this entrypoint and source licenses/notices are admitted under `docs/reports/`.

## Erdős–Woods finite search (R56)

From this checkout, run `mise -C Meta/erdos-woods exec http:trureturing-erdos-woods -- trureturing-erdos-woods --steps 2 --limit 2000` to reproduce the five control pairs. Use `--steps 3 --limit 200000` for the three-position control, or set the upper bound to 4,294,967,293 to reproduce the full R56 scan. [Original report and commands](https://github.com/the-omega-institute/trureturing-tools/blob/a50a76303fd1d870f885f4145d5b9b90c3590350/tools/scripts/agent/openproblem/SCREENED-OUT-R52.md)
