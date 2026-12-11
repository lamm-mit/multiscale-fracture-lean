# Supersonic Fracture: one source-driven rebuild
This package contains every approved layout and palette, the label-clearance/alignment engine, an adaptive renderer for changed graphs, and four titleless movie renderers. It bundles **no static graph inventory, proof source or cached artwork**. Python 3.11+, NumPy, SciPy, Pillow, Liberation Sans fonts, Inkscape and (for MP4) FFmpeg are required.

After obtaining the desired Lean commit in your own checkout, run:
```bash
python -m pip install -r requirements.txt
python atlas.py --repo /path/to/multiscale-fracture-lean \
  --out /path/to/output --layout all --animate --require-clean
```
All configured variants regenerate as PNG, SVG and PDF; the default MP4 set contains titleless progressive portrait and landscape films, a cinematic overview-and-detail film, and a full-frame optical proof journey. The portrait/cinematic/zoom use the strong Dendrite Noctilux by default and landscape uses Arbor Noctilux. Choose `--movie-modes portrait,landscape,cinematic,zoom` or a subset; add `--animation-variants all` to animate every design, or supply comma-separated stems. Use `--svg-only` to skip PNG/PDF, not animation. Customize `--animation-width` (portrait), `--movie-width` (landscape/cinematic), `--animation-fps`, and `--animation-duration`. `--validate-movies` checks inputs without rendering.

The default target is the umbrella module `LatticeFracture`, covering the entire imported library, including the analytical generalizations. The actual supersonic result remains labeled Macroscopic scale; the umbrella is retained as an unlabeled aggregation node. To render only the original certified result dependency closure, pass `--target LatticeFracture.Range.Interval`.

For new dimensions or target modules:
```bash
python atlas.py --repo /path/to/repo --out /path/to/output \
  --target MyTheory.TwoDimensional.Result --potential MyTheory.Atomistic.Potential \
  --layout all --animate --require-clean
```
`--target` and `--potential` are actual local Lean module names. The latter must be in the import closure of the former. No source files are altered or generated. The script does not fetch, pull, change branches or execute Lean. The selected commit is local HEAD, not necessarily the newest remote commit; obtain the desired commit before running. Omit `--require-clean` if you intentionally want to visualize a dirty working tree. Always put output outside the checkout for clean builds.

Every variant is produced from fresh source. Original tailored 1D layouts are attempted when their known module structure remains compatible; for new or substantially changed graphs the same palette/style is reproduced using adaptive geometric layouts. The manifest records which renderer produced each variant. To select styles see `python atlas.py --help`; optional `--source-dir` specifies alternate Lean source directories (repeatable), and `--labels` supplies a JSON object of module names to concise conceptual headings, forcing adaptive layouts. Font alignment uses common left/right outer text anchors; title, graph and leader bounds are measured separately with conservative clearances and assertions.

This is a **module import graph and named declaration membership map**, not exact theorem-proof-term dependencies. The source extractor masks nested comments/string literals and recognizes conventional named theorem/lemma declarations. Unusual Lean syntax or macro-generated declarations may require elaborator-aware extraction. The highlighted spine is a real import path; it does not independently certify the scientific theorem or prove that every imported file is used by it. The full graph inventory and every count derive dynamically from the current source, and output includes fresh `modules_full.json`, `declarations.json`, and `atlas-manifest.json` recording HEAD, dirty status, per-file content hashes, target/potential, selected path, counts and label clearance reports. A content check detects source changes during rendering.

The progressive animation reads the freshly generated SVG and fresh imports. Its semantic validation matches actual source module nodes and import edges exactly; dependency stages activate in topological order, declaration terminals follow their owning modules, and the final frame is the actual artwork. It does not use frozen screenshots or a fixed node count. Animating every palette/geometry may be time-consuming.

Optional automatic rebuild: `ci/rebuild-fracture-atlas.yml` is a **draft**, not installed or pushed. If desired, put this package under `viz/` and copy the workflow to `.github/workflows/`. On Lean changes or manual dispatch, it checks out that commit, reads the source with contents-read permission, and uploads generated artwork + four titleless movies to Actions artifacts. Review and approve before publishing any private outputs.

Testing: `python test_source.py`. See `test-report.json` for parser, graph, format, animation, source-commit and dirty-check tests. Every target-closure Lean file was read at a pinned GitHub commit; all source blob identities matched the subsequently observed main tree. The extracted current inventory was reconstructed as Lean text fixtures to test all static and four movie renderers. This is not a local full source checkout or Lean kernel build. The code's own checkout extraction is tested on independent clean Git fixtures and rejects a dirty checkout under --require-clean.

The four titleless movies can also be run directly from fresh SVG/JSON. See `animation/README.md`. The generator validates exact node, import and named-declaration identity multisets for every SVG, not only counts. No generated images, movies, source inventories, or proof changes belong in the code directory.

## True 3D movies and interactive atlas

The source-only 3D extension in [`3d/`](3d/README.md) uses the same current-source renderer, whole-library defaults and concept callouts. Regenerate both rotating 3D MP4s and the standalone, offline Three.js website from your current checkout:

```bash
python -m pip install -r viz/3d/requirements.txt
npm --prefix viz/3d/explorer ci
python viz/3d/rebuild_3d.py --repo . --out ../fracture-3d --explorer --movies --require-clean
```

Run these commands from the repository root. The explorer has matching Dendrite and Protein Fibers geometry, orbit/pan/zoom, interactive dependency playback and source search. No deployment or workflow is activated. The output includes private source names; review before publishing.
