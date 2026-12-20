Mathematical results catalog
============================

The website is a static view of this repository. Use a complete Git clone
and Node.js 22.12 or later. Run these commands from site/.

    npm ci --ignore-scripts
    npm test
    npm run build
    npm run check

The build reads published notes, documents, indexes and record data from
HEAD. Commit reviewed input changes locally before previewing them. Serve
dist/ locally, for example with python -m http.server --bind 127.0.0.1
--directory dist 8080 on one line. Visit http://127.0.0.1:8080/math-results/.
The site uses its project path even in development. Output and the build
manifest in .cache/ are local. A stale output file stops the checks. A
fresh clone gives a clean build without touching a previous deployment.

Results and citations
---------------------

Edit the repository's existing subject and companion tables. A project
row links its README and a companion row links a note or exact heading.
Keep those paths and heading IDs stable. The builder also reads the featured
table and the PDF and TeX pairs. It checks the byline and extracts the title
from the manuscript. Review new formats and contributor changes explicitly.
Editorial and verification labels stay in the notes and indexes.

Each entry and PDF receives a unique BibTeX key and a URL pinned to the
commit. The snapshot date identifies the cited catalog edition. VERSIONS.md
records the dates and previous versions of the underlying work.

External record
---------------

Reports via GitHub Issues are public suggestions. Read the linked passages
and check the version and scope before adding a record. Keep the discussion
publicly verifiable. Do not copy personal correspondence or unpublished work.

* records.json contains one entry per outside work. Use a stable id, an ISO
  source date, byline, title, scope, https source and exact catalog targets.
  Pin the relevant catalog commit. Add reference for a second passage or
  material for a cited paper file. List all relevant targets on one row.
  A citation that also applies a result is classified as use. Never infer
  an independent confirmation from a citation or from machine acceptance.
  Supported categories are citation, use, confirmation and correction.
* receipts.json holds only accepted public Is It Solved Lean builds.
  Run npm run receipts -- ID to retrieve a candidate or npm run receipts
  to compare all saved rows to the service. These read-only checks require
  internet access. Review the revision, directory and named statements
  before including an entry. No build depends on live API responses.
* For a correction, preserve the earlier source and identify the precise
  change. A correction to the mathematics belongs in the note, version
  history and a new release as well.

Publication
-----------

The maintainer publishes the source to main first. From a clean checkout
of that exact revision run the tests and build above, then npm run pages
for local validation. To update the site run npm run pages -- --publish.
This verifies the manifest against Git blobs and pushes a new commit to
gh-pages, preserving its history. No extra site files belong on main.
GitHub Pages serves the root of gh-pages. Confirm the live footer revision,
sample result, citation download, and /math-results/record/ after each
publication. If needed, correct the source in a new commit and republish.
