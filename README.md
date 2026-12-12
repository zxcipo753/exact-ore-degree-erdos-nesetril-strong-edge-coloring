# The Erdős–Nešetřil conjecture for large Ore-degree

Qian Peng (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and Peiwei Wu · December 13, 2026

[Preprint](main.pdf) · [LaTeX source](main.tex) · [Citation](CITATION.cff)

## Main theorem

Let $D=4a+r\ge 2\cdot10^{1000}$ be an integer, with $0\le r\le3$. For every finite simple graph $G$ with maximum edge weight $\theta(G)=\max_{uv\in E(G)}(d(u)+d(v))\le D$,

$$
\omega(L(G)^2)\le\chi'_s(G)\le f_{\mathrm{Ore}}(D)
=5a^2+2ar+\lfloor r^2/4\rfloor.
$$

Both maxima equal the right side, uniformly in graph order. This proves the conjecture of Chen, Huang, Yu, and Zhou for all sufficiently large Ore-degrees. In each row, replace the vertices of a five-cycle by independent bags of the listed sizes and join consecutive bags completely.

| Ore-degree bound | Exact maximum | Cyclic bag sizes |
|---|---|---|
| $4a$ | $5a^2$ | $(a,a,a,a,a)$ |
| $4a+1$ | $5a^2+2a$ | $(a+1,a,a,a,a)$ |
| $4a+2$ | $5a^2+4a+1$ | $(a+1,a+1,a,a,a)$ |
| $4a+3$ | $5a^2+6a+2$ | $(a+2,a+1,a,a,a)$ |

For $D=2\Delta$ this recovers the sharp maximum-degree bound $\Delta^2+\lfloor\Delta/2\rfloor^2$. The paper also proves the exact formula for $0\le D\le5$. It makes no claim about the exact unrestricted coloring maximum for $6\le D<2\cdot10^{1000}$.

## Reproduction

Keep [the certificate](certificate_ore.txt) beside [the verifier](verify_exact_ore_en.py). Run either command from this directory using Python 3 and its standard library. The repeat timings in Section 9 used Python 3.8.10 (default) and Python 3.13.5 (Miniconda).

~~~sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_exact_ore_en.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_exact_ore_en.py
~~~

Both modes produce the same 89 lines ending in `PASS`. The verifier checks the certificate digest and expands the five identities in Section 2.2 using exact arithmetic. All 118,950 residual coefficients are nonnegative. H and P4 each have the specified 20 zeros. The other three blocks are strictly positive. The program also checks rational estimates, finite examples and 54 named negative controls. The general counting, structural, extension and probabilistic arguments are proved in the manuscript.

| File or stream | Bytes | SHA-256 |
|---|---:|---|
| `verify_exact_ore_en.py` | 60,124 | `c4a8baba2f783b1271330a6fe5bc8510b7c8e563de42f4bbdc086fcc06a77cd8` |
| `certificate_ore.txt` | 4,514,688 | `b8a8f69170635b9d7402dea4b36599a4ffd57e9b215af653d56b3fdf607b8931` |
| Standard output | 4,612 | `8859a443c8d58ccc0d875952a9b6e807c60d2bfa64874a40f7b6bcb5b0febc4b` |

Build the preprint with `tectonic main.tex`.

## License

[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE).
