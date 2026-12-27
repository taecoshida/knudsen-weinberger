# Statements

## Conventions

Let $E$ be a nonempty metric space. Write $S(\mu)$ for the support of a probability measure and $P(E)$ for the set of all finitely supported probability measures on $E$. The topology $Q$ is the quotient of the disjoint union of $E^m\times\Delta^{m-1}$ over all positive integers $m$ by equality of represented measures. Here the list $(x_i,a_i)_{i=1}^m$ represents $\sum_i a_i\delta_{x_i}$. Use subspace topologies throughout. Write $L$ for the Lévy–Prokhorov topology, $W_p$ for the Wasserstein topology with $1\le p<\infty$, and $P_n$ for at most $n$ support points, $n\ge1$. Put $d_{\rm TV}(\mu,\nu)=\sup_A|\mu(A)-\nu(A)|$ for Borel $A$. A map is support decreasing if $S(T\mu)\subseteq S(\mu)$, allowing equality. All spaces and products can be taken in ordinary topology.

For a family $K$ of nonempty finite subsets of $E$ containing all singletons and closed under nonempty subsets, write $P(K)=\{\mu\in P(E):S(\mu)\in K\}$. A subscript on $P$ denoting a topology is also used on its subspaces.

## C01

On $P(E)$ one has $L\subseteq W_p\subseteq Q$, and $L$ is the topology induced by integration against bounded continuous real functions. On $P_n(E)$ the subspace topology from $Q$ is also the quotient of lists of length $n$. For each fixed $n\ge2$ the topologies $L$ and $Q$ on $P_n(E)$ are equal if and only if $E$ is compact.

## C02

For every $n$ there is a continuous support decreasing map $P_n(E)_L\to P_n(E)_Q$ commuting with isometries of $E$. Every such map is a homotopy inverse to the continuous identity in the opposite direction, by homotopies on both sides whose supports at all times are contained in the starting support. For every $\epsilon>0$ the map can be chosen with $\sup_\mu d_{\rm TV}(\mu,T\mu)<\epsilon$.

## C03

For continuous $f:E\to B$ with $B$ any space, let $P_n(f)$ consist of the measures in $P_n(E)$ whose support is contained in one fiber. Project to its common image in $B$. At each $n$ the identity from $Q$ to $L$ is a homotopy equivalence over $B$. Section existence is the same for $L,W_p,Q$. The least $k\ge0$ allowing a section at $n=k+1$, with empty minimum $+\infty$, is therefore the same. The comparison also applies separately to any common fibration replacement having metrizable total space.

For every nonempty path connected metrizable $X$, use the based endpoint map on paths starting at a fixed basepoint for category, and evaluation on free paths at $i/(r-1)$ for $0\le i<r$ for sequential complexity. Paths have compact-open topology. With the preceding normalization, writing the $Q$ values on the left and the $L$ values on the right, one has
$$
\operatorname{acat}(X)=\operatorname{dcat}(X),\qquad
\operatorname{ATC}_r(X)=\operatorname{dTC}_r(X)\quad(r\ge2).
$$

## C04

There exists a jointly $L$-continuous family $T_s:P(E)\to P(E)$ for $0\le s\le1$, commuting with isometries, with $T_0=\mathrm{id}$, $S(T_s\mu)\subseteq S(\mu)$ and $d_{\rm TV}(\mu,T_s\mu)\le s/2$. For each fixed finite $p\ge1$ it is also continuous for $W_p$ on both sides, and from $L$ to $W_p$ at positive times. For every open $U\supset S(\mu)$ and $s>0$, all $(\nu,t)$ sufficiently close to $(\mu,s)$ in $L\times(0,1]$ satisfy $S(T_t\nu)\subset U$. It is jointly continuous for $Q$ on both sides, including time zero.

## C05

The following conditions on $K$ are equivalent.

1. Every $x\in E$ has an open neighborhood in which the cardinalities of members of $K$ contained in that neighborhood are bounded.
2. There exists a continuous support decreasing map $P(K)_L\to P(K)_Q$.
3. For every space $Z$ and every assignment $z\mapsto\mathcal A(z)\subseteq K$ closed under nonempty subsets, existence of a continuous $u:Z\to P(K)$ with $S(u(z))\in\mathcal A(z)$ is independent of the choice $L,W_p,Q$.

Under these conditions, the identities from finer to coarser topologies are homotopy equivalences through support decreasing maps and homotopies. The infima over the admissible maps of any fixed real-valued objective on set maps uniformly continuous for the supremum total variation metric also agree, with empty infimum $+\infty$.

## C10

A subset $C\subseteq P(E)$ is compact for $Q$ if and only if it is compact for $L$, the support sizes on $C$ are bounded, and the union of those supports has compact closure in $E$. Consequently if $Z$ is Hausdorff and compactly generated (final for its compact subspaces), an $L$-continuous map $Z\to P(E)$ is $Q$-continuous exactly when its support sizes are bounded and its combined support has compact closure on every compact subset of $Z$. The bounds and compact sets may depend on that subset.
