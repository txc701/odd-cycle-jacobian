# Checked reduction from the odd-cycle determinant to the basis-pair classification

Let \(G,H\) be finite simple graphs without isolated vertices, on \(n,m\ge3\)
vertices. Let \(K=\mathbb Q(x_{ik})\), and let \(\mathcal H(G,H)\) be the
Jacobian over \(K\) whose rows correspond to
\((\{i,j\},\{k,l\})\in E(G)\times E(H)\) and whose columns correspond to the
variables \(x_{ik}\).

The proposed reduction is correct, with one terminology clarification:
"alternating row or column scaling" below means an infinitesimal scaling of
rows or columns of the variable matrix \(X=(x_{ik})\), producing a right-kernel
vector of the Jacobian. It does not mean scaling rows of the Jacobian itself.

## 1. Full column rank excludes leaves

Suppose \(v\) is a leaf of \(G\), with unique neighbor \(u\). Define a tangent
vector \(y\in K^{nm}\) by

\[
y_{v,k}=x_{u,k}\quad(1\le k\le m),\qquad y_{a,k}=0\quad(a\ne v).
\]

For a generator associated with an edge not incident with \(v\), its
directional derivative along \(y\) is zero. For the edge \(\{v,u\}\) and an
edge \(\{k,l\}\) of \(H\), the generator is, up to sign,

\[
x_{v,k}x_{u,l}-x_{v,l}x_{u,k},
\]

and its directional derivative is
\(x_{u,k}x_{u,l}-x_{u,l}x_{u,k}=0\). Thus
\(\mathcal H(G,H)y=0\), while \(y\ne0\). Hence full column rank excludes a
leaf in \(G\). Transposing the role of the two graph coordinates gives the
same conclusion for a leaf of \(H\).

## 2. Equality of row and column counts forces 2-regularity

Assume \(\mathcal H(G,H)\) has full column rank and
\(|E(G)||E(H)|=nm\). Since there are no isolated vertices and Step 1 excludes
leaves, every vertex of both graphs has degree at least two. Therefore
\(|E(G)|\ge n\) and \(|E(H)|\ge m\). Their product is \(nm\), so equality holds
in both inequalities. Each graph has average degree two and minimum degree two;
hence every vertex has degree two. Thus both graphs are disjoint unions of
cycles.

## 3. Even cycle components give a kernel vector

Let \(C\) be an even cycle component of \(G\). Choose alternating signs
\(s_i\in\{1,-1\}\) on its vertices and define

\[
y_{i,k}=s_i x_{i,k}\quad(i\in V(C)),\qquad y_{a,k}=0\quad(a\notin V(C)).
\]

For a generator based on an edge \(\{i,j\}\) of \(C\), its directional
derivative is \((s_i+s_j)\) times that generator and is zero. Generators from
other components have derivative zero as well. Hence \(y\) is a nonzero
right-kernel vector. The column-coordinate analogue excludes an even cycle
component of \(H\). Consequently, a basis pair must consist of disjoint unions
of odd cycles.

## 4. The odd-cycle target supplies the converse

If \(G=\bigsqcup_r G_r\) and \(H=\bigsqcup_s H_s\), then rows, columns, and
variables partition by component pairs. After permutations,
\(\mathcal H(G,H)\) is block diagonal with blocks
\(\mathcal H(G_r,H_s)\). When all components are odd cycles, each block is,
up to row signs and relabeling, the square Jacobian \(A_{|G_r|,|H_s|}\).
Therefore the main odd--odd determinant statement makes every block
invertible. Their direct sum has full column rank, and
\(|E(G)||E(H)|=|V(G)||V(H)|=nm\).

Thus the uniform odd--odd determinant theorem, together with the elementary
arguments above, proves the characteristic-zero basis-pair classification in
Conjecture 1.10. None of these reductions proves that the odd-cycle blocks are
invertible; that remains the exact target of this pilot.
