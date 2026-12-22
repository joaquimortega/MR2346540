# Guide for independent referees
You did not write what you review. Find problems before the statements are frozen. For every declaration check: (1) truth as written in Lean
(junk values: log 0, x/0, non-integrable Bochner integrals, ⊤*0, rpow, derivatives of non-differentiable functions, limsup/liminf over ⊥, null sets, z = 0, ζ = z, empty sets, degenerate ε); try to build
counterexamples, use numerics; (2) faithfulness to the printed paper (`literature/2007JAnalyse.pdf`, authoritative); (3) minimal hypotheses, no unused ones; (4) completeness of the written proof for
a literal implementer, library names exist, **the argument is the one of the paper unless the document gives a reason**; (5) interfaces between modules agree, no duplicates; (6) NOTEBOOK candidates against the PDF.
Write `reviews/rvN_….md`: verdict per module; numbered findings (declaration, blocker/major/minor, reason, exact proposed fix). Change no other file.
Final message: verdicts, blockers and majors, one line each.
