# Response to HexagonMath Moderator and v3 Changelog (`hexagon:2612.07737v2` -> `v3`)

Thank you for the careful review of `v2` and for inviting a revised submission under the same identifier. Every point raised in your note identified a real scope overstatement, an omitted formal hypothesis, or a missing literature acknowledgement. In preparing `v3`, we narrowed the title, abstract, and headline claims to match strictly what is established, added two self-contained proved results (Lemma 1 and Corollary 1) that sharpen the exact mathematical bridge on Points 1 and 2, credited Forbes and Guruswami (Proposition 6.2) with a full technical comparison on Point 3, and live-verified all 24 bibliography entries.

---

## Point-by-Point Response to Moderator Note

### 0. Title and Abstract Scope Alignment

- **Issue in `v2`:** The subtitle *"Characteristic-2 Collapse, Codimension-2 Jet Elimination, and the Complete Obstruction Atlas"* overstated the scope of the 27-route survey (which does not rule out every conceivable proof method) and of the standalone order-3 Lean formalization, while the Abstract blurred small-base exhaustive maxima with lifted-domain global optima and blurred Lean-verified inequalities with external numerical applications.
- **Resolution in `v3`:**
  - **Revised Title:** *The Local-Derivative Wall for Plain Reed-Solomon Proximity: Characteristic-2 Collapse, Codimension-2 Jet Bounds, and a 27-Route Obstruction Atlas*.
  - **Revised Abstract & Introduction:** Strictly distinguishes (i) proved theorems, (ii) Lean 4.36.0 machine-checked statements (with all explicit hypotheses), (iii) text-level compositions of archived Lean lemmas (Corollary 1) and external numerical applications (Remark 3 and Proposition 5), and (iv) constructive lifted lower-bound witnesses versus exhaustive maxima on small base codes or restricted word families. Also removed overbroad "complete" labels in Section 1, Section 2.2 (*"$H_4$-Coset Sylvester Audit"*), and Table 10 (*"Six-invariant algebraic audit"*).

---

### 1. Proposition 1, Table 4, and Lifted vs. Base-Domain Optima

- **Moderator request:** Distinguish list sizes obtained by construction or by searches on smaller base domains from global optima on the lifted domains, and narrow the corresponding headline claims unless global upper bounds are established.
- **Resolution in `v3`:**
  - **New Proved Equivalence (Lemma 1, *Exact Pulled-Back List Equivalence for Odd-Divisor $V_{21}^*$ Lifts*):** For $V_{21}^* = Z_W^{-1}(\mathbb{F}_{2^{16}})$, odd divisor $m_0 \mid 65{,}535$ ($d_{\mathrm{mul}} = 65{,}535 / m_0$, $K_0 = \lceil m_0/2 \rceil$, $d_1 = 2^{15} - 1 - (K_0 - 1) d_{\mathrm{mul}} \ge 1$), partial-fiber twist $Q_1(y)$ vanishing on $S_1 \subset \pi^{-1}(1)$ ($|S_1| = d_1$), and $Q_2(X) = Z_W(X)/(X - x_*)$, we prove that for every $A_0 \in \{1, \dots, m_0 - 1\}$ and every $g \in \mathrm{RS}[H_{m_0}, K_0]$, the lifted codeword $f_g(X) = Q_2(X) Q_1(Z_W(X)) g(Z_W(X)^{d_{\mathrm{mul}}}) \in \mathcal{C}_{\mathrm{pull}} \subset \mathrm{RS}[V_{21}^*, 2^{20}]$ satisfies
    $$|\{x \in V_{21}^* : f_g(x) = w(x)\}| \ge 32(d_{\mathrm{mul}} A_0 + d_1) + 31 \iff |\{z \in H_{m_0} \setminus \{1\} : g(z) = w_0(z)\}| \ge A_0.$$
    (For $m_0 = 15, K_0 = 8, d_1 = 2{,}184$, this yields exact lifted thresholds $1{,}328{,}191$ at $A_0 = 9$ and $1{,}467{,}999$ at $A_0 = 10$; for $m_0 = 17, K_0 = 9, d_1 = 1{,}927$, it yields $1{,}418{,}655$ at $A_0 = 11$.)
  - **Strict Separation in Proposition 1 and Table 4:**
    - For the $H_{15}$ witnesses ($L = 134$ at $0.633331$ and $L = 11$ at $0.699996$), combining Lemma 1 with the exhaustive syndrome searches ($33{,}554{,}431$ scale-normalized representatives covering all $17{,}895{,}697$ lines of $\mathbb{P}^6(\mathbb{F}_{16})$ at $A_0 = 9$, and all $268{,}435{,}455$ nonzero syndromes in $\mathbb{F}_{16}^7$ at $A_0 = 10$) proves exact optimality **strictly on the punctured base code $\mathrm{RS}_{\mathbb{F}_{16}}[H_{15} \setminus \{1\}, 8]$ and across the pulled-back subcode $\mathcal{C}_{\mathrm{pull}}$ of this $\mathbb{F}_{16}$ lift family**. Over unrestricted words in $\mathrm{RS}[V_{21}^*, 2^{20}]$, these are explicitly labeled **constructive lower bounds**, with no global upper bound claimed on $V_{21}^*$.
    - For $H_{17}$ ($L = 48$ at $0.676467$), $H_{18}$ ($L = 9, 21, 315, 3{,}433$), degree-$\le K$ ($M = 48$), multi-radical $Q$-twist ($L = 39$), and the $\mathbb{F}_{256}$ $Z_W$-coset line ($B_q = 207$), every entry is explicitly labeled as a **construction (lower bound)** with no exhaustive base or lifted search.
    - For the multi-radical $\mathrm{RM}(2, d)$ sweep ($L_0 = 32 \to 112$), Proposition 1(3) and Table 4 explicitly label these as **family-restricted maxima within $\{w_\beta\}$** rather than global optima on $\mathbb{F}_{2^d}$.
    - Removed every occurrence of *"globally optimal"* applied to $V_{21}^*$ across the Abstract, Introduction, Table 1 (Route 9), Figure 1 Panel (b) and caption, Proposition 1, the `BF64` domain-selection note, and Table 4.

---

### 2. Theorem 6(2), Appendix B, and Abstract: Layer-Density Hypothesis and Formal vs. Numerical Boundary

- **Moderator request:** State the layer-density hypothesis required by the archived formal result in Theorem 6(2) and Appendix B, distinguish formally verified inequalities from their numerical applications, and adjust the Abstract accordingly.
- **Resolution in `v3`:**
  - **Verbatim Formal Statement in Theorem 6(2) (`O3B2Crack.lean`, 2,408 LOC):** Theorem 6(2) now states verbatim the exact **layer-density hypothesis (`hlayer`)** required by `b2Crack_layers_bound` (`O3B2Crack.lean:2316`): given a normalized layer record `rows : Layers \mu` (`rows.scale > 0`, `0 <= rows.R(i) <= 1`, `\mu * rows.scale <= \sum_{i < rows.n} rows.R(i)`) and a rational denominator `denom > 0`,
    $$\forall\, i < \mathrm{rows.n}, \qquad \mathrm{rows.R}(i) \;\le\; \frac{\dim_\Omega N.V(i)}{\mathrm{denom} \cdot (A_S + 1)(B_T + 1)}.$$
    Theorem 6(2) separates the three formally machine-checked components inside `O3B2Crack.lean`: (a) the unconditional dimension bound `finrank_net_le_wzTailCount` and vanishing `wzTailCount_zero_of_gt_half`; (b) the **conditional** layer-mass inequality `b2Crack_layers_bound` assuming `hlayer`; and (c) the three standalone `decide +kernel` rational inequalities `b2Crack_thresh_box3_4000` ($< 93/1000$), `b2Crack_thresh_box3_6000` ($< 93/1000$), and `b2Crack_thresh_box3_4000_2060` ($< 108/1000$). (Exact Lean hypotheses were also added to Theorem 6(1) and Theorem 6(3).)
  - **New Proved Discharge Across All 24 Certified 71.50-Bit Bins (Corollary 1):** Combining four declarations already individually machine-checked in the archived 16-file Lean 4.36.0 closure (`b2Crack_layers_bound` and `b2Crack_thresh_box3_4000` in `O3B2Crack.lean`; `O3Supply.bound_at` in `O3Net6.lean:1838`; and `bin_in_book7150_full_moving_floor` in `O3Survey6.lean:643`) with an exact 24-bin horizon check ($N.\mathrm{top}(P) + 883 C \le \mathrm{O3Scale.H}(b, h)$ for all $24/24$ bins covering $h \in [1, 15{,}091]$ at $71.50$ bits), Corollary 1 proves unconditionally that every `O3Supply` instance discharges `hlayer` verbatim with $\mathrm{denom} = V_4(4004, 1770)/864$ and rules out any axis-independent, non-collapsed, separable prime $P \subset R_6$ having $N.\mathrm{top}(P)/(4004 C) \le \mathrm{val}(b.\mathrm{t0Int})$.
  - **Explicit Separation in Remark 3, Table 5, Appendix B, Table 8, and Abstract:** Remark 3 and Appendix B (including Table 8) state explicitly that `O3B2Crack.lean` is a standalone endpoint module (not imported by `O3OuterStitch.lean` or `K72FreeL16.lean`), so the composition in Corollary 1 (and constructing `O3Supply` from a raw `TwoPole7150` bundle), the external $71.65$-bit numerical gap comparison ($< 0.093, < 0.108$ vs. external gaps $0.30$ to $0.83$), and the analytical order-4 ($R_7$) extension in Proposition 5 are not stored as combined Lean declarations.

---

### 3. Forbes and Guruswami, Proposition 6.2, and Relationship to Theorem 10(1)

- **Moderator request:** Acknowledge the earlier folded-Wronskian nonvanishing result discussed in Forbes and Guruswami, Proposition 6.2, and explain how Theorem 10(1) relates to it.
- **Resolution in `v3`:**
  - **Full Credit and Citations Added:** Cited M. A. Forbes and V. Guruswami, *Dimension expanders via rank condensers*, Proc. APPROX/RANDOM 2015, LIPIcs 40, pp. 800-814, 2015 (full version: arXiv:1411.7455), Construction 2.7 and Proposition 6.2, together with its stated lineage: Guruswami and Kopparty (*Explicit subspace designs*, Combinatorica 36(2):161-185, 2016; FOCS 2013), Forbes, Saptharishi, and Shpilka (*Hitting sets for multilinear read-once algebraic branching programs, in any order*, STOC 2014, pp. 867-875), and Forbes (*Polynomial Identity Testing of Read-Once Oblivious Algebraic Branching Programs*, Ph.D. thesis, MIT, 2014, Theorem 5.4.3).
  - **Sharpened Theorem 10(1), Dedicated Remark 5, and Expanded Proof in Appendix C:**
    - Explicitly identifies $W_{1,\omega,\dots,\omega^{m-1}}(g_1,\dots,g_m)(X) = \det[g_j(\omega^{i-1} X)]_{1 \le i,j \le m}$ with the folded-Wronskian determinant $\det(W_{m,\omega}(X) M)$ of Forbes and Guruswami (Construction 2.7, with $n = K_{\mathrm{deg}}, r = m$), and states explicitly that Theorem 10(1) does not claim priority for multiplicative nonvanishing or the reduced-degree bound $\le m(K_{\mathrm{deg}} - m)$ proved in Forbes and Guruswami, Proposition 6.2.
    - Expands the Cauchy-Binet proof in Appendix C using both leading-degree echelon form ($k_1 > \dots > k_m$) and trailing-degree valuation echelon form ($\ell_1 < \dots < \ell_m$) to establish exact subspace formulas $\deg W = \sum_{j=1}^m k_j$, $\ord_0(W) = \sum_{j=1}^m \ell_j$, and exact reduced degree $\deg(W / X^{\ord_0(W)}) = \sum_{j=1}^m (k_j - \ell_j) \le m(K_{\mathrm{deg}} - m)$ (recovering Proposition 6.2 sharply).
    - Highlights what Theorem 10(1) adds for our plain-RS obstruction analysis: on $H_N$ at rate $\rho = 1/2$ (where $0 \notin H_N$), even the tighter reduced degree $\deg(W / X^{\ord_0(W)}) = m(N/2 - m)$ exceeds $N$ for generic $m$-tuples whenever $m \ge 3$ and $N > 2m^2/(m - 2)$, blocking direct simple-zero counting on $H_N$; and records the additive characteristic-2 counterpart on $\mathbb{F}_2$-subspaces $V_d$.

---

## Full Live Bibliography Verification & Corrections (`24/24` Verified and Cited)

Every bibliography entry was live-verified via web search against publisher records (DBLP, Springer LNCS, LIPIcs, ACM/IEEE, Annals of Mathematics, IACR ePrint, arXiv). Corrections applied in `v3`:

1. **`Hab24` -> `Hab25` (Fixed conflated entry):** `v2` paired the title of Haböck's 2022 FRI summary (ePrint 2022/1216) with the report number 2024/1571 (*Basefold in the List Decoding Regime*). Replaced with `Hab25`: U. Haböck, *A note on mutual correlated agreement for Reed-Solomon codes*, IACR ePrint 2025/2110, 2025, and added `ACFY25` alongside `BCIKS20, Hab25` at the MCA citation.
2. **`DP24` -> `DP25` (Corrected venue/year/pages):** B. E. Diamond and J. Posen, *Succinct arguments over towers of binary fields*, updated from EUROCRYPT 2024 to **Proc. EUROCRYPT 2025, LNCS 15604, pp. 93-122, 2025** (preliminary version: ePrint 2023/1784).
3. **`BCPZZ26` (Corrected title and 5th author initials):** Updated from *"Deterministic list decoding..."* and `Z. Zheng` to exact title ***"Algorithmic list decoding of Reed-Solomon codes up to capacity"*** and fifth author **`K. Z. Zheng`** (Kai Zhe Zheng), arXiv:2609.08005, September 2026.
4. **`ACFY24`:** Added verified volume **LNCS 14929** (CRYPTO 2024, pp. 380-413).
5. **`ACFY25`:** Updated to published **Proc. EUROCRYPT 2025, LNCS 15604, pp. 214-243, 2025** (preliminary version: ePrint 2024/1586).
6. **`GGMT23`:** Updated from `to appear` to published ***Ann. of Math.*, 201(2):515-549, 2025** (arXiv:2311.05762).
7. **`DEP80`:** Added issue number `56(2):129-165, 1980`.
8. **`GZ23`:** Corrected exact title wording (`polynomial-size alphabets`).
9. **`Lov18` & `YH19`:** Both were present in `v2`'s bibliography without an inline `\cite`; now cited at the GM-MDS discussion in Proposition 7(1), yielding 24/24 cited entries with zero uncited items.
10. **Added 4 verified references:** `FG15` (Forbes & Guruswami, APPROX/RANDOM 2015 / arXiv:1411.7455), `FSS14` (Forbes, Saptharishi & Shpilka, STOC 2014 / arXiv:1309.5668), `For14` (Forbes, MIT Ph.D. thesis, 2014), and `GK16` (Guruswami & Kopparty, Combinatorica 2016 / FOCS 2013).

---

## Build, Metadata, Hygiene, and Visual QA Verification Summary

- **Compilation (`tectonic`):** 48 pages (letter, `612 x 792 pts`), **0 errors, 0 warnings, 0 overfull hboxes, 0 underfull hboxes, 0 undefined citations/references**.
- **Clean-room source archive test (`paper2_v3_hexagon_source.zip`):** Unzipped and compiled in a fresh empty temporary directory with **0 errors, 0 warnings, 0 overfull/underfull hboxes**.
- **PDF metadata & linearization (`qpdf` + `pdfinfo`):** `Optimized: yes`, blank `/Info` metadata (`Custom Metadata: no`, `Metadata Stream: no`, zero `Title`/`Author`/`Creator`/`Producer`/`CreationDate` fields).
- **Text hygiene (`main.tex` and compiled `main.pdf` via `pdftotext`):** `0` Unicode em dashes (`U+2014`), `0` Unicode en dashes (`U+2013`), `0` LaTeX `---`, `0` internal workflow/AI/local-path leaks, `0` sparse pages (`< 600` chars).
- **150-DPI visual QA (`pdftoppm` + image inspection):** Inspected all 28 modified pages at 150 DPI; detected and resolved a Figure 1 Panel (b) stem-box overlap (p. 9) and an equation-number wrap on Lemma 1 eq. (1) (p. 12), re-rendered and verified clean on all recheck pages.
