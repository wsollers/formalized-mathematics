# Introduction to Real Analysis: coverage

**Lean was not run. All proof drafts remain unverified.** Implemented counts
authored definitions and proof scripts; referenced counts directly reused
notions. Open counts original statements not established as printed. The
totals include separate records for corrections and counterexamples.

| Chapter | Scope | Exercise headings | Implemented | Referenced | Open |
|---|---|---:|---:|---:|---:|
| 1 | The Real Numbers, §§1.1–1.3, PDF 10–38, printed 1–29 | 59 | 256 | 7 | 8 |
| **Total** | **271 records** | **59** | **256** | **7** | **8** |

## Chapter 1

Reviewed the preface (PDF 7–9), the chapter and its selected answers
(PDF 560–561, ending at line 12 on 561). No external manual was used.
The 12, 23 and 24 exercise headings yield 23, 33 and 62 exercise records
respectively, counting lettered parts separately. Of these 118 records,
115 have proof drafts and three are open as printed. There are 42 links
to selected answers. Source locations and declaration names are in
[`coverage/manifest.json`](coverage/manifest.json).

The eight [open records](coverage/issues.json) have separate witnesses and
corrections:

- **1.2.8, 1.2.19(b), 1.3.17:** starting at a fixed point prevents strict
  decrease; row zero does not cancel; the empty set does not attain extrema.
- **1.2.22 and Example 1.3.11:** an unrestricted quotient can be undefined;
  the original grid covers the segment but its first center is inadmissible.
  The drafts include the identity on its domain and a midpoint subcover.
- **Selected answers to 1.3.1(a), 1.3.2(b), 1.3.5(a):** one endpoint is
  included incorrectly, a nested intersection has the wrong lower bound,
  and an extra set expression omits boundary points. The exercises have
  independent answers. In 1.3.5(c) the missing separator in the printed
  negative ray is read as punctuation, with endpoint −3.

**Next:** Chapter 2, PDF 39 (printed 30). Its selected answers begin on
PDF 561 at line 13.
