# Earliest strictly increasing grid assignment

For natural-number lower bounds $b_i$, place the first item at $p_0=b_0$. Choose $p_{i+1}=\max(b_{i+1},p_i+1)$, the least natural slot meeting the lower bound and strictly exceeding the previous slot. Induction shows that every other admissible assignment lies coordinatewise above this one.

The last-slot constraint $p_i\le r$ holds exactly when $b_j+i-j\le r$ for every $j\le i$. In the successor step the previous cap is $r-1$ when $r\ge1$. A zero cap cannot accommodate a successor.

For nonnegative real demands $x_k$ take $b_k=\lceil x_k\rceil$. The minimum achievable maximum forward displacement through index $i$ is
$$\max_{0\le k\le i} (p_k-x_k)=\max_{0\le k\le i}\max_{0\le j\le k}(\lceil x_j\rceil+k-j-x_k).$$
For $x=(1/4,1/2,10)$, the selected slots are $(1,2,10)$ and the displacements are $(3/4,3/2,0)$. The prefix maximum is $3/2$ even though the last displacement is zero.
