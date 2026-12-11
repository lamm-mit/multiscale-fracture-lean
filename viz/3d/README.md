# Supersonic Fracture — 3D motion and interactive proof atlas

This source-only extension reuses `../atlas.py` (the original 2D atlas renderer). It lifts its source-validated Dendrite and Protein Fibers geometry into true volumetric coordinates, then uses the **same generated data** for rotating, progressively constructed MP4s and a responsive interactive Three.js explorer. There is no stored graph inventory, compiled bundle, movie or Lean proof in this directory.

## Rebuild from your current checkout

From the repository root, with Python 3.11+, Node.js 20+, and FFmpeg (libx264) for optional movies:

```bash
python -m pip install -r viz/3d/requirements.txt
npm --prefix viz/3d/explorer ci
python viz/3d/rebuild_3d.py --repo . --out ../fracture-3d \
  --explorer --movies --require-clean
```

The selected source is the local Git checkout, not a remote branch. Obtain the desired commit before running; the script never pulls, modifies Lean or executes the prover. The output must be outside the checkout. The clean-checkout option ensures a definite commit; omit it to intentionally visualize local changes (the resulting metadata marks the tree dirty). The two render inputs are checked against the same source-content hash, target and commit. Default output includes:

- Fresh Dendrite and Protein Fibers SVGs and graph manifests in `source-*/`; exact shared 3D geometry datasets as JSON.
- Two rotating 3D H.264 MP4s (portrait Dendrite and landscape Protein Fibers; 36 s, 24 fps).
- A standalone `Supersonic-Fracture-3D-Explorer.html` containing both designs, source data, Three.js and interface. It works offline; open it directly in a recent WebGL-enabled browser.

Omit `--movies` for data and website only, or omit both flags for geometry JSON alone. Choose `--layout dendrite` or `--layout protein-fibers`, `--palette noctilux|prism|ultraviolet|volcanic`, or customize `--duration`, `--fps`, and `--movie-scale`. Liberation Sans fonts are recommended for movie callouts. A movie can also be rerendered from an existing JSON via `python viz/3d/render3d.py --data PATH --out OUTPUT.mp4`. For a new dimensional formulation, select actual local Lean modules using `--target`, `--potential`, and optionally `--labels` or repeatable `--source-dir`. The default target is `LatticeFracture` (whole imported library); the original, restricted result can be selected with `--target LatticeFracture.Range.Interval`. There is no default dependency on any older source inventory or hard-coded module counts.

## Website and controls

Open the generated HTML without a server or network connection. For later authorized deployment, place the HTML in your static website directory as `index.html`. It includes private source module and declaration names, so review disclosure before publishing. Nothing in this PR publishes the site or installs a workflow.

Drag to orbit, pinch/wheel to zoom, and right-drag to pan. Reset restores the front projection. Auto orbit rotates the camera. Switch structures and nine palette families (including white backgrounds). Play, scrub or step through logical module dependencies; Complete restores the full graph. Search actual module and named declaration names; click nodes for their imports, imported-by modules and declaration memberships. On a clean Git checkout the inspector can link to the exact source file at the commit in this repository. Concept headings use responsive side gutters; labels are suppressed on narrow screens or can be turned off.

To rebuild only the webpage from already generated, matching geometry:

```bash
node viz/3d/explorer/build.mjs --out ../fracture-3d/index.html \
  ../fracture-3d/dendrite-noctilux.json ../fracture-3d/protein-fibers-noctilux.json
```

The build rejects mixing layouts from different commits, content hashes, targets or source inventories. JavaScript packages and platform-specific esbuild binaries are locked in `explorer/package-lock.json`, using Three.js 0.180.0 and esbuild 0.25.9; both MIT licenses are in `explorer/licenses/`. Python packages are pinned in `requirements.txt`; NumPy and SciPy have BSD-style licenses and Pillow uses HPND. No third-party libraries are vendored.

## Scientific meaning

The structure shows actual local module imports (from dependency to dependent) and named theorem/lemma declarations branching from their owning module. It is a **module import graph and named declaration membership map**, not an exact theorem proof-term dependency graph, independent Lean kernel audit, physical simulation, or chronology of discovery. A highlighted spine is an actual local import path from the selected potential toward the target; the default includes the macroscopic interval-result module, labeled **Macroscopic scale**. The umbrella remains an unlabeled top aggregation node; attenuated administrative import edges are still present. Front geometry is reused from the 2D atlas, while depth and curve widths are artistic visualization coordinates. The graph stage tags express a dependency-before-dependent topological rank, not physical time. Source manifests record input hashes, selected scope and checkout state.

## Tests

Run `python viz/3d/test_3d.py` from any directory. It creates a temporary clean Git source fixture, checks module/edge/declaration identities, endpoints, stages, actual spine, macroscopic/umbrella labels and modification detection, then destroys its own temporary fixture. Run the full entrypoint against a local checkout for release verification. To test movie encoding quickly, add `--movies --duration 8 --fps 2 --movie-scale .28`. Browser QA can be run via `explorer/test-browser.cjs` (requires a separately installed Playwright with Chromium; see comments in that script). No snapshots or generated test outputs are committed.
