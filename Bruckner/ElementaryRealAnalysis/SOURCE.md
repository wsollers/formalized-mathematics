# Elementary Real Analysis

Brian S. Thomson, Judith B. Bruckner and Andrew M. Bruckner, second edition
(2008). [Landscape PDF](https://people.math.sc.edu/girardi/m5545/TBB-AllChapters-Landscape.pdf),
1,013 pages. The source used for this work has SHA-256
`4a843b932c0cb0bdc3e2532683ca2b89b2281110875e40db410c0af82a102b6d`.
The PDF, renders and text extractions are not part of the repository.

`coverage/manifest.json` uses **one-based PDF positions**, separately from the
printed labels. Both endpoints are inclusive. Line numbers count the lines of
each page's `get_text("text").splitlines()` in PyMuPDF 1.28.6, including
headers. For a multi-page span the first and last lines belong to the first
and last page respectively. The rendered formula takes precedence over text
extraction. An unnumbered claim such as `p026_l05` starts at PDF 26, line 5.

Volume I begins at PDF 23, Volume II's first chapter at 559. Appendix A
begins at 965; its notes continue through 991 despite the index bookmark
pointing earlier. Front matter and the index are navigation aids.
