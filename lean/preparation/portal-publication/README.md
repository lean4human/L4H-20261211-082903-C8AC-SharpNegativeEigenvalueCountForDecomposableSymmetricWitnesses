# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp negative eigenvalue count for decomposable symmetric entanglement witnesses

## Original statement

    For every integer $d\ge 1$, does there exist a positive semidefinite operator $X$ on $\mathbb{C}^d\otimes\mathbb{C}^d$ satisfying $P_\vee X P_\vee=X$ such that $P_\vee X^\Gamma P_\vee$ has exactly $d(d-1)/2$ strictly negative eigenvalues, counted with multiplicity? Here $P_\vee$ is the orthogonal projection onto the symmetric subspace and $\Gamma$ is partial transposition on the second tensor factor.

## Source or original work

    Gabriel Champagne, Nathaniel Johnston, Mitchell MacDonald and Logan Pipes, Spectral Properties of Symmetric Quantum States and Symmetric Entanglement Witnesses. Section Six, item f, on printed page twenty of the first arXiv version from 2021. The item asks to strengthen Theorem Six in Section Five, subsection One. The paper appeared in Linear Algebra and its Applications in 2022.

## Definitions and assumptions

    In the standard product basis $\{e_i\otimes e_j:1\le i,j\le d\}$, the projection and partial transpose are given by
    $$P_\vee(e_i\otimes e_j)=\frac{e_i\otimes e_j+e_j\otimes e_i}{2},\qquad
    (X^\Gamma)_{(i,j),(k,\ell)}=X_{(i,\ell),(k,j)}.$$
    The domain for $X$ includes singular positive semidefinite operators. The count can be taken on the full tensor product because $P_\vee X^\Gamma P_\vee$ is zero on the orthogonal complement of the symmetric subspace.
