# Supersonic Fracture • Astra cinematic renderer

A silent, two-scale proof film. The complete dendrite grows at left; an optical close-up at right follows the construction and lingers on a real named Lean declaration at each stop. The rectangular corner marks on the overview indicate the camera field; briefly brightened terminal filaments are actual declaration-membership strokes. All narration is visual. No atomistic animation or MD footage.

## Rebuild
Use Python 3.11+, NumPy, Pillow, ffmpeg (with libx264), Inkscape and a Helvetica/Arial-compatible font such as Liberation Sans. The source checkout remains untouched.

First regenerate a source-indexed SVG and imports JSON with the companion Lean atlas CLI, for example:

    python atlas.py --repo /path/to/multiscale-fracture-lean --layout dendrite-strong --palette noctilux --svg-only --out build/figures

With cinematic.py and build_proof.py side by side, run:

    python cinematic.py --svg build/figures/dendrite-strong-noctilux.svg --imports build/figures/modules_full.json --out build/Supersonic-Fracture.mp4

For a different target/potential pair, pass the same --target and --potential to both commands. Defaults: 36 s, 24 fps, 1600 × 900. Use --width 1920 for full HD. The renderer writes JSON with the exact input hashes, source counts, highlighted route, and selected camera stops/real declaration names. Optional ASTRA_MOVIE_CACHE reuses verified-input geometry masters under a key derived from artwork, imports, renderer, timing, and target.

## What is (and is not) proved by the visualization
The graph is validated against actual local **module imports** in the supplied Lean graph. No importing module is activated before the local modules it imports. Source theorem/lemma names are looked up by membership in each file, **not** represented as theorem-to-theorem dependencies. The movie does not replay Lean kernel proof states, use editing chronology, or certify the extracted statements. A camera transition is not a dependency edge. Multiple valid orders of independent modules are possible; within a stage branches may grow simultaneously. The atomistic potential is the first focal stop; logically prior independent infrastructure is visible before it. The final focal stop is the target module. The selected potential-to-target path is obtained from real directed imports, not from a continuum bridge.

Editing logic never relies on old module counts. An existing concept is used only when its anchored module is present in this SVG, and declaration names are read and verified before they can appear. Every output is private until you choose to share it; this renderer does not push to Git, install CI or change your checkout.

## Clean graph-only builds

No zoom, extra captions, or inset: the complete geometry and existing non-overlapping labels are progressively revealed in valid dependency order. The fitted canvas keeps the full original figure, without rotation or distortion.

```
python graph_only.py --svg build/figures/dendrite-strong-noctilux.svg --imports build/figures/modules_full.json --format portrait --width 1080 --out build/portrait.mp4
python graph_only.py --svg build/figures/arbor-noctilux.svg --imports build/figures/modules_full.json --format landscape --width 1600 --out build/landscape.mp4
```

The explanatory cinematic renderer now has no decorative rules above the right-hand captions. For all three formats, refresh the SVG and import JSON from the new Lean checkout before invoking the animation renderer.

The explanatory film now displays only the primary mathematical concept heading; the exact selected declaration remains in the verification JSON but is not displayed as a subtitle.

## Full-frame proof travel

Pass `--zoom-only` to cinematic.py for one uninterrupted optical field, no overview, and only the primary concept headings. It renders a higher-resolution geometry master from the current Lean SVG for richer close-ups.

All movie formats omit the main title. Concept labels remain and the source static SVG is not modified.
