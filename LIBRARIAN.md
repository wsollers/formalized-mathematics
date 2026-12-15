# Looking up a source with the Librarian

Use the Librarian to answer questions about a printed book, such as which
natural numbers index a sequence or what an author means by a limit at an
endpoint. Use the Lean declaration to establish how this repository models it.

1. Identify the edition from the book's `SOURCE.md` where available. In a
   Librarian-enabled client, use `/librarian books <author>` to identify the
   volume and `/librarian contents <book>` to locate the section.
2. Search for the author's words. For example, try
   `/librarian search author:Rudin chapter:3 Cauchy sequence`. If a symbol
   gives poor results, search for the name of the concept. Look up the
   defining passage as well as the theorem that uses it.
3. Open the page using `/librarian read <book> p. <printed page>` or use
   `PDF <number>` for the PDF page. Inspect the page image when OCR could
   change a subscript, inequality, prime or endpoint. Record an uncertain
   reading in the book's issue notes if the image is inconclusive.
4. Cite the title and edition, section or result number, printed page, PDF
   page and line span. In the book's representation notes, pair that citation
   with the Lean declaration and any theorem relating it to Mathlib.

The slash commands are client commands. From a shell with access to the
configured Librarian service, use its REST API. Set `LIBRARIAN_URL` to the
service base URL for your installation. In PowerShell:

```powershell
$base = $env:LIBRARIAN_URL.TrimEnd('/')
Invoke-RestMethod "$base/v1/status"
$query = @{ query = 'Cauchy sequence'; k = 5; mode = 'hybrid' } | ConvertTo-Json
Invoke-RestMethod "$base/v1/search" -Method Post -ContentType 'application/json' -Body $query
```

Wait for `ready` before searching and follow the returned `page_url` to
read a hit. The companion checkout `../AdventuresInMathematics/notes/librarian.md`
documents the local host and client commands. The Librarian checkout's
`docs/network.md` describes connection setup and authenticated deployments.
