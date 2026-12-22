# How large a ground set do bounded intersections need?

Shrish Premkrishna · December 22, 2026

[Read the paper (PDF, 8 pages)](paper/bounded-intersections.pdf) · [TeX source](paper/bounded-intersections.tex) · [Check the Lean proof](lean/README.md)

Take a family of $s$-element subsets of an $n$-element set in which any two members have at least one and at most $k$ common points, $2\le k\le s-2$. If all members share a point, counting $k$-sets shows that there are at most

$$
P=\binom{n-1}{k}\Big/\binom{s-1}{k}
$$

of them. Deza, Erdős and Frankl proved this bound for every such family when $n$ is large, and Deza, Erdős and Singhi did so earlier for $k=2$. [Ago and Katona](https://arxiv.org/abs/2604.20529v3) proved it for $n\ge s^{5/2}$ and asked for the real threshold. Their branching argument, carried further, gives $n\ge\max(2s^2,s^{2+1/k})$ (Proposition 1). The paper also shows:

* $n\ge 4s^2$ is sufficient for every $k$. This is better than Proposition 1 when $s>4^k$.
* For $k=2$ and $s\ge41$, $n\ge s^2-2s+3$ is sufficient.
* For $k=2$, $n=s^2-3s+4$ is not sufficient if $s-2\ge3$ is a prime power. There is a family with $P+1$ members.

So for $k=2$ and infinitely many $s$ the threshold is known up to a linear term. In all upper bounds, equality holds exactly for Steiner systems with one new point added to every block. The gap for $k=2$ and the true threshold for $k\ge3$ remain open.

Lean checks the proposition, the three theorems, including the equality cases, and the corollary. The remarks in Section 7 are not formalized. One of them quotes a linear programming bound, which `python3 checks/lp.py` recomputes exactly. No proof depends on it.

**Provenance.** AI agents (OpenAI Codex and Anthropic Claude) produced the arguments, the formalization, the literature search and the manuscript. No person has checked them as of the date above. The literature search was incomplete and no claim of priority is made.

The paper is licensed under [CC BY 4.0](paper/LICENSE), the Lean code and the script under the [MIT license](lean/LICENSE). `make pdf` rebuilds the paper with TeX Live.
