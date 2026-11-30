# Body increments of bilateral Hurwitz triangles

Write the three sign coordinates of each of the eight addresses in the order $i,j,k$, from most to least significant bit. A one bit denotes the positive sign. Set $u_a=(1+a_1i+a_2j+a_3k)/2$, $G(q)=u_aq\bar u_b$, $U=G(1)$ and $V=G(U)$. On the directed triangle $1,U,V,1$ the body increment from $p$ to $q$ is $\bar p q$. All arithmetic in the model uses Hamilton quaternions over the rationals.

For every one of the 64 ordered addresses, the three real parts are $1-h/2$, where $h$ is the Hamming distance of the signs. The sum of their imaginary parts is the pure quaternion with vector $-hb/2$. The sign of this vector follows the indicated directed triangle and body-frame product.

For each of the 24 addresses with $h=2$, there is a unique coordinate $j$ with $V=b_j e_j$. Holding $b$ fixed gives one left address for each of the three axes. Across all right addresses each of $+i,-i,+j,-j,+k,-k$ occurs four times. The counts evaluate $V$ after two actual gate applications. The finite checks use kernel reduction.

The same Hamilton conventions and signs as the eight named octants in the earlier bilateral-gate module are used here, with binary addresses ranging from the all-negative octant at zero to the all-positive octant at seven. The triangle sum and signed endpoint histogram supply the finite quaternion input for the horizontal lift and hidden-route results. [Orbit and prior gate model](https://github.com/the-omega-institute/trureturing/pull/36192) · [Gate triangle and connection](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7268003932) · [Hidden horizontal frames](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7268063828)
