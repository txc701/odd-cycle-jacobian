# Lemma 1: a strict mixed-difference pattern reduces the Jacobian to an incidence matrix

## statement

Let \(n,m\geq 3\), and let \(w=(w_{ij})\in\mathbb Z^{n\times m}\), with
cyclic indices. Put

\[
d_{ij}=w_{ij}+w_{i+1,j+1}-w_{i,j+1}-w_{i+1,j}.
\]

Suppose every \(d_{ij}\) is nonzero. Define a graph \(\Gamma(d)\) on the
vertices \((i,j)\in\mathbb Z/n\mathbb Z\times\mathbb Z/m\mathbb Z\), with
one edge for each \((i,j)\), as follows:

\[
 d_{ij}<0:\quad \{(i,j),(i+1,j+1)\},\qquad
 d_{ij}>0:\quad \{(i,j+1),(i+1,j)\}.
\]

If the square unsigned incidence matrix of \(\Gamma(d)\) is nonsingular,
then \(\det A_{n,m}(X)\) is a nonzero polynomial over \(\mathbb Q\).

## proof

Let

\[
B(X)=A_{n,m}(X)\operatorname{diag}(x_{ab}).
\]

Thus

\[
\det B(X)=\left(\prod_{a,b}x_{ab}\right)\det A_{n,m}(X).
\]

In row \((i,j)\) of \(B\), the columns \((i,j)\) and \((i+1,j+1)\)
both have entry

\[
M^+_{ij}=x_{ij}x_{i+1,j+1},
\]

whereas the columns \((i,j+1)\) and \((i+1,j)\) both have entry

\[
-M^-_{ij}=-x_{i,j+1}x_{i+1,j}.
\]

Substitute \(x_{ab}=t^{w_{ab}}\). The difference between the \(t\)-degrees
of \(M^+_{ij}\) and \(M^-_{ij}\) is exactly \(d_{ij}\). In every row, divide
by the smaller of these two powers of \(t\). If \(d_{ij}<0\), the resulting
row at \(t=0\) has two \(+1\)'s at the first displayed pair of columns. If
\(d_{ij}>0\), it has two \(-1\)'s at the second pair. Therefore the matrix at
\(t=0\) is obtained from the unsigned incidence matrix of \(\Gamma(d)\) by
multiplying some rows by \(-1\).

Consequently, for an integer \(S\),

\[
\det B(t)=t^S(c+\text{terms of strictly larger \(t\)-degree}),
\]

where \(c\) is, up to sign, the determinant of that incidence matrix. If the
incidence matrix is nonsingular, then \(c\neq0\), so
\(\det B(t)\neq0\) as a Laurent polynomial. Since
\(\prod x_{ab}\neq0\) under this substitution, \(\det A_{n,m}(X)\) cannot
be the zero polynomial. \(\square\)

# Lemma 2: an explicit realizable sign pattern

## statement

Let \(3\le n\le m\) be odd and write \(m=n+2q\). There is an integer matrix
\(D=(D_{ij})\) with zero row sums and zero column sums whose signs are the
following binary pattern \(E=(E_{ij})\):

1. For \(0\le j\le n-2\), \(E_{ij}=1\) exactly when
   \(i+j\equiv0\pmod n\).
2. For \(0\le r<q\), in column \(j=n-1+2r\), \(E_{ij}=1\) exactly when
   \(i\ne1\); in column \(j=n+2r\), \(E_{ij}=1\) exactly when \(i=2\).
3. In the final column \(j=m-1\), \(E_{ij}=1\) exactly when \(i=1\).

Here \(D_{ij}>0\) exactly when \(E_{ij}=1\). Moreover, there are integer
weights \(w_{ij}\) whose cyclic mixed differences equal \(D_{ij}\).

## proof

For \(0\le j\le n-2\), set

\[
D_{ij}=\begin{cases}
n-1,&i+j\equiv0\pmod n,\\
-1,&\text{otherwise}.
\end{cases}
\]

For every \(0\le r<q\), put

\[
D_{i,n-1+2r}=\begin{cases}-(n-1),&i=1,\\1,&i\ne1,\end{cases}
\]

and

\[
D_{i,n+2r}=\begin{cases}n-1,&i=2,\\-1,&i\ne2.\end{cases}
\]

Finally set

\[
D_{i,m-1}=\begin{cases}
n-1+qn,&i=1,\\
-1-qn,&i=2,\\
-1,&i\notin\{1,2\}.
\end{cases}
\]

Every displayed column has sum zero, and its signs give exactly \(E\). To
check row sums, first imagine completing the first \(n-1\) columns with the
usual last column of the reverse-permutation pattern. That omitted column is
\(n-1\) in row \(1\) and \(-1\) elsewhere, and the resulting \(n\)-by-\(n\)
matrix has every row sum zero. Each inserted pair of columns has rowwise sum
\(-n\) in row \(1\), \(n\) in row \(2\), and zero elsewhere. The actual final
column is obtained from the omitted column by adding \(qn\) in row \(1\) and
subtracting \(qn\) in row \(2\). Hence all row sums are also zero.

It remains to realize \(D\) as cyclic mixed differences. For representatives
\(0\le i<n\), \(0\le j<m\), define

\[
w_{ij}=\sum_{0\le a<i}\sum_{0\le b<j}D_{ab},
\]

with an empty sum equal to zero. Away from the last row and column, direct
subtraction gives

\[
w_{ij}+w_{i+1,j+1}-w_{i,j+1}-w_{i+1,j}=D_{ij}.
\]

When either index wraps around, the same identity follows from the zero
column sums or zero row sums; at the corner it follows from both. Thus the
identity holds cyclically everywhere. \(\square\)

# Lemma 3: the selected-edge graph is odd-unicyclic

## statement

For the pattern \(E\) in Lemma 2, let \(\Gamma_E\) have vertex set
\(\mathbb Z/n\mathbb Z\times\mathbb Z/m\mathbb Z\) and the edge belonging to
cell \((i,j)\)

\[
E_{ij}=0:\ \{(i,j),(i+1,j+1)\},\qquad
E_{ij}=1:\ \{(i,j+1),(i+1,j)\}.
\]

Then \(\Gamma_E\) is connected and unicyclic, and its unique cycle has length
\(m\). In particular, the cycle is odd and the square unsigned incidence
matrix of \(\Gamma_E\) has determinant of absolute value \(2\).

## proof

Write \(n=2h+1\) and define

\[
H=\{1,2,4,6,\ldots,2h\},\qquad
O=\{0,3,5,\ldots,2h-1\}.
\]

First omit the edges belonging to the final column \(j=m-1\), thereby cutting
the torus open between columns \(m-1\) and \(0\). Denote the resulting layered
graph by \(F\). We claim that \(F\) is a forest with exactly \(n\) components:

- one central component contains precisely the left-boundary vertices in
  rows \(H\) and precisely the right-boundary vertices in rows \(H\);
- for every row in \(O\), there is one distinct component meeting only the
  left boundary in that row and one distinct component meeting only the right
  boundary in that row.

Here “precisely” concerns boundary vertices; the components also contain
interior vertices. We verify the claim, including acyclicity.

Begin with the first \(n\) columns and only the first \(n-1\) interfaces. On
column \(j\), relabel a vertex \((i,j)\) by \(k=i+j\pmod n\). Across each of
these interfaces the selected edges are

\[
\{(1,j),(1,j+1)\},\qquad
\{(k,j),(k+2,j+1)\}\quad(k\ne0).
\tag{1}
\]

Thus, on adjoining the next column, the boundary components at coordinates
\(1\) and \(n-1\) are joined (the new boundary coordinates \(1\) and \(3\)
belong to the joined component), coordinates \(k=2,\ldots,n-2\) propagate to
\(k+2\), coordinate \(2\) is born as a new isolated boundary component, and
the old coordinate \(0\) ceases to meet the moving boundary.

For completeness, the recurrence also proves that every join just mentioned
is between distinct components. Name the initial component labels
\(L_0,\ldots,L_{2h}\), and name the new component born at step \(t\) by
\(R_t\). After \(t\) interfaces, the labels in the component at boundary
coordinate \(1\) are exactly

\[
\begin{cases}
\{L_1\}\cup\{L_{2h-2s}:0\le s<t\},&0\le t\le h,\\
\{L_1,L_2,L_4,\ldots,L_{2h}\}\cup
\{R_s:1\le s\le t-h\},&h\le t\le2h.
\end{cases}
\tag{2}
\]

At coordinate \(2h=n-1\), the label is \(L_{2h-2t}\) for \(t<h\), and
\(R_{t-h+1}\) for \(t\ge h\). These labels do not occur in the corresponding
set in (2), so the two components to be joined at the next step are distinct.
The edge list (1) proves (2) and the coordinate-\(2h\) formula by induction.
It also shows that no other new edge can create a cycle: all other edges
attach a new vertex to one old component, while the new isolated coordinate
compensates for the single join. Starting from \(n\) isolated vertices, the
graph therefore remains a forest with \(n\) components.

After \(2h=n-1\) steps, the initial rows in \(H\) have merged into one
component, while the initial rows in \(O\) have become distinct left-only
components. On the moving boundary, the central component occurs at

\[
k\in\{0,1,3,5,\ldots,2h-1\},
\]

and the remaining coordinates \(2,4,\ldots,2h\) are distinct right-only
components. Since \(k=i+n-1=i-1\pmod n\) on that boundary, these are exactly
the row sets \(H\) and \(O\), respectively. This proves the claim for the
core strip.

Each additional pair of interfaces preserves the claim. The first column of
the pair has \(E_{ij}=0\) only in row \(1\). Its new row \(2\) joins the old
central component (through old row \(1\)) to the old right-only component in
row \(3\), while new row \(1\) is isolated. (Here and below row labels are
read modulo \(n\), so row \(3\) means row \(0\) when \(n=3\).) The central
component meets the new boundary in rows

\[
\{0,2\}\cup\bigl(O\setminus\{0\}\bigr).
\]

The second column has \(E_{ij}=1\) only in row \(2\). Its new row \(2\) joins
that central component (through old row \(3\)) to the right-only component in
old row \(1\), while new row \(3\) is isolated. The central boundary rows are
therefore restored to \(H\). All other boundary components merely propagate.
At each interface one distinct component is joined to the central component
and one new isolated component is born, so the forest and its \(n\)-component
boundary description are preserved. Repeating this for all \(q\) pairs proves
the claim about \(F\).

Now restore the \(n\) final-column edges. The row \(i=1\) edge joins the
right-boundary vertex in row \(2\) to the left-boundary vertex in row \(1\),
both already in the central component. For \(i\ne1\), the edge joins right
row \(i\) to left row \(i+1\). If \(i\in O\), this attaches the right-only
component in row \(i\) to the central component in row \(i+1\in H\). If
\(i\in H\setminus\{1\}\), it attaches the left-only component in row
\(i+1\in O\) to the central component in row \(i\in H\). Thus the other
\(n-1\) edges attach all \(n-1\) noncentral tree components, while the row
\(1\) edge creates exactly one cycle. Hence \(\Gamma_E\) is connected and
unicyclic.

It remains to record the cycle parity. If \(q=0\), the vertices

\[
z_i=(i,1-i\bmod n)\qquad(i\in\mathbb Z/n\mathbb Z)
\]

form the unique \(n\)-cycle. If \(q>0\), the final row-\(1\) edge, together
with the following path in the open strip, is the unique cycle:

\[
\begin{aligned}
(2,m-1),&(3,m-2),(4,m-3),(3,m-4),(4,m-5),\ldots,\\
&(3,n),(4,n-1),z_3,z_4,\ldots,z_{n+1}=(1,0).
\end{aligned}
\]

The subscripts on the \(z\)'s and all row coordinates in this display are
read modulo \(n\). Consecutive vertices are joined by exactly the choices
defining \(E\). The part down to \(z_3\) has \(2q+1\) edges, and the part from
\(z_3\) to \(z_{n+1}=z_1\) has \(n-2\) edges. Together with the restored
final edge, the cycle length is
\(2q+1+n-2+1=n+2q=m\), which is odd.

Finally, the unsigned incidence matrix of a connected unicyclic graph can be
reduced, by expanding successively at leaf columns, to the unsigned incidence
matrix of its unique cycle. The latter has determinant of absolute value \(2\)
for an odd cycle (and \(0\) for an even cycle), as follows immediately from
the two possible alternating products in its determinant expansion. Hence the
incidence determinant here has absolute value \(2\). \(\square\)

# Theorem: odd-cycle Jacobian determinant over the rationals

## statement

Work over \(\mathbb Q\). For odd integers \(n,m\ge 3\), let \(x_{ij}\) be
independent variables indexed by \(i\in\mathbb Z/n\mathbb Z\) and
\(j\in\mathbb Z/m\mathbb Z\). All indices below are cyclic. Define

\[
p_{ij}=x_{ij}x_{i+1,j+1}-x_{i,j+1}x_{i+1,j},
\]

and define the \(nm\)-by-\(nm\) Jacobian

\[
A_{n,m}(X)=
\left(\frac{\partial p_{ij}}{\partial x_{ab}}\right)_{(i,j),(a,b)}.
\]

Prove or disprove that

\[
\det A_{n,m}(X)\ne 0
\quad\text{in}\quad
\mathbb Q[x_{ij}:i\in\mathbb Z/n\mathbb Z,
j\in\mathbb Z/m\mathbb Z]
\]

for every pair of odd integers \(n,m\ge 3\).

An affirmative solution requires one uniform argument for all odd \(n,m\).
A refutation requires a specific odd pair together with an exact proof that
the determinant vanishes identically, for example a nonzero kernel vector over
\(\mathbb Q(x_{ij})\). A rank-deficient numerical specialization is not a
refutation.

This is exactly the odd--odd part of Conjecture 6.8. Proposition 1.4 identifies
the relevant generic Jacobian rank with analytic spread in characteristic zero.

## proof

The assertion is symmetric in \(n\) and \(m\): transposing \(X\) merely
permutes the generators and variables in the Jacobian. We may therefore
assume \(n\le m\).

Take the integer matrix \(D\), its sign pattern \(E\), and the integer weights
\(w\) from Lemma 2. By Lemma 3, the graph selected by those signs is connected
and has one odd cycle, so its square unsigned incidence matrix is nonsingular.
Lemma 1 applied to these weights now gives

\[
\det A_{n,m}(X)\ne0.
\]

The construction depends only on \(m=n+2q\), so it applies uniformly to every
odd pair \(3\le n\le m\), and symmetry covers the remaining order. \(\square\)
