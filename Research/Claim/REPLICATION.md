# Six-harmonic crest-factor proof replication

The minimum absolute peak is $m_\star/\sqrt{12}\approx 0.735940270$. The minimum conventional crest factor is $2m_\star/\sqrt{12}\approx 1.471880541$. Here $m_\star$ is the last coordinate of the unique real tuple satisfying `CFM.Six.Contact.InBox q` and `CFM.Six.Contact.equations q = 0`. The signal has RMS $1/2$ for every phase choice.

Run `bash verify.sh` from the replication repository root. The verifier uses the Lean and Mathlib versions in `lean-toolchain` and `lake-manifest.json`, elaborates `CFM.Six.caseA`, and checks its transitive axioms. The proof uses `propext`, `Classical.choice`, and `Quot.sound`.

The `MathResearch.CFM6.Proof` module checks root isolation, the whole-period peak bound, local strictness, the phase symmetries, and RMS. The 128 subdivision batches in `MathResearch/CFM6` check the signed time witnesses, and `MathResearch.CFM6.CoverData` assembles the eight chart conclusions used by `Research/Claim/Main.lean`.

## Optional bounded build

On machines that need to limit parallel compilation, first obtain the pinned Mathlib cache with `lake exe cache get`. From the repository root, prebuild the certificate batches with up to four Lake processes and then run the same verifier.

```bash
lake --wfail build MathResearch.CFM6.Cover:olean
find MathResearch/CFM6 -name 'CoverPart*.lean' -print0 |
  xargs -0 -P 4 -I '{}' bash -c '
    module=${1%.lean}
    lake --wfail build "${module//\//.}:olean"
  ' _ '{}'
bash verify.sh
```

## Optional certificate regeneration

The shipped tree contains preorder midpoint splits, signed witness indices, and local leaves. The Python replay checks the exact rational witness bounds. The emitter recreates the Lean batches and their assembly in a temporary directory.

```bash
python3 -I Research/Claim/generators/replay_phase_cover.py \
  Research/Claim/certificate-inputs/phase-cover.tree
cover_dir=$(mktemp -d)
python3 -I Research/Claim/generators/emit_phase_cover.py \
  Research/Claim/certificate-inputs/phase-cover.tree --module-dir "$cover_dir"
for source in "$cover_dir"/*.lean; do
  cmp "$source" "MathResearch/CFM6/${source##*/}" || exit 1
done
```

Use Python 3.11 with SymPy 1.13.3 for the centered contraction generator and the rational epigraph and secant replay.

```bash
python3 -I Research/Claim/generators/generate_contact_isolation.py --emit > /tmp/cfm6-isolation.lean
python3 -I Research/Claim/generators/replay_contact_bounds.py
```
