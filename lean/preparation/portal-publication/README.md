# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The path graph maximizes the connection count needed for an approximate unitary design

## Original statement

    Fix integers $q\ge 2$ and $t\ge 2$ and a multiplicative error tolerance $\epsilon>0$. Let $G$ be a connected simple undirected graph on $n\ge 3$ sites, each with local Hilbert space $\mathbb C^q$. In a circuit of $s$ gates, choose the edge for each gate independently and uniformly from $E(G)$. At each chosen edge apply an independent normalized Haar unitary on the two sites and the identity on all other sites. Write $\Phi_{G,s}^{(t)}$ for the resulting ensemble's moment channel
    $$
    \Phi_{G,s}^{(t)}(X)=\mathbb E_U[(U^\dagger)^{\otimes t} X U^{\otimes t}],
    $$
    where the expectation includes both edge choices and gates. Write $\Phi_{\mathrm{Haar}}^{(t)}$ for the same channel with normalized Haar measure on $\mathrm U(q^n)$. Define $s_G$ as the least nonnegative integer $s$ for which both maps
    $$
    (1+\epsilon)\Phi_{\mathrm{Haar}}^{(t)}-\Phi_{G,s}^{(t)}
    \qquad\text{and}\qquad
    \Phi_{G,s}^{(t)}-(1-\epsilon)\Phi_{\mathrm{Haar}}^{(t)}
    $$
    are completely positive.
    
    Let $C_G$ be the mean connection count of the sampled gate-location word of length $s_G$, as defined below. Belkin, Allen and Clark conjecture that the path $P_n$ on the same number of sites attains the maximum:
    $$
    C_G \le C_{P_n} < \infty.
    $$
    They also conjecture that $C_{P_n}=\Theta(\log n)$. For each fixed $q,t,\epsilon$, there must be constants $a,b>0$ and an integer $N\ge 3$ such that for every integer $n\ge N$,
    $$
    a\log n \le C_{P_n}\le b\log n.
    $$

## Source or original work

    Daniel Belkin, James Allen and Bryan K. Clark, Apparent Universal Behavior in Second Moments of Random Quantum Circuits, revised preprint, July 2026. Section Three point Five, Conjecture Four, page Nine. The connection count is defined in Appendix B, subsection One, Definition Six, page Twenty Six.

## Definitions and assumptions

    For a fixed ordered word $w$ of gate locations, its law is the probability measure on $\mathrm U(q^n)$ induced by composing independent Haar gates at those locations in circuit order. A connected block is a consecutive subword whose edges span a connected graph on all $n$ sites. The connection count of $w$ is the supremum of the numbers of blocks in partitions into connected blocks of any word with the same law as $w$. The supremum is zero if no connected block is possible. The mean connection count averages this exact count over the random location word. The equality of laws refers to the full distribution of the implemented unitary. Equivalent words may have different lengths.
    
    The formal statement includes attainment of the design thresholds and uses finite mean counts there. The design order starts at two, the order studied in the paper, and ranges over all higher orders. The comparison starts at three sites. On two sites there is only one connected simple graph and a Haar gate on its sole edge may be split into arbitrarily many equivalent Haar gates.
