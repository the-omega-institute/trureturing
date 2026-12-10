using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information;

internal sealed class AlgebraOTOCLongTimeMinimumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/AlgebraOTOCLongTimeMinimum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/andreadakis2024scrambling");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a block structure with sectors of type (n_J, d_J), J = 1, ..., r, and D = sum_J n_J d_J, the non-resonant long-time average of the algebra OTOC over all eigenbases of the D-dimensional Hilbert space is at least 1 - (sum_J d_J + sum_J n_J - r) / D, and the product basis attains this value. This proves the conjecture of F. Andreadakis, E. Dallas and P. Zanardi (arXiv:2312.13386, Section IV).",
        H("The minimum of the long-time algebra OTOC"),
        Blocks(
            Node("proj", "The projection onto the algebra", ProjFormula(F.Id("projA"),
                    F.Id("partialTraceLeft"), F.Id("n"), true),
                "The Hilbert space is the direct sum over J of C^{n_J} tensor C^{d_J}, indexed by Idx(n, d), the pairs (J, (a, b)) with a < n_J and b < d_J. The algebra A acts as the identity on each C^{n_J} and arbitrarily on each C^{d_J}. Its Hilbert-Schmidt projection keeps the diagonal block X_J of X, traces out the first factor and spreads the result evenly over it: P_A(X) is the block-diagonal matrix with blocks (1/n_J) I_{n_J} tensor Tr_{n_J}(X_J).",
                "projA", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("projp", "The projection onto the commutant", ProjFormula(F.Id("projAc"),
                    F.Id("partialTraceRight"), F.Id("d"), false),
                "The commutant A' acts arbitrarily on each C^{n_J} and as the identity on each C^{d_J}. Its Hilbert-Schmidt projection is the block-diagonal matrix with blocks Tr_{d_J}(X_J) tensor (1/d_J) I_{d_J}.",
                "projAc", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("ket", "Rank-one operators of an eigenbasis", KetFormula(),
                "For a matrix U whose columns phi_k form the eigenbasis, ketBra(U, k, l) is the operator |phi_k><phi_l|, with entries U(i, k) times the complex conjugate of U(j, l).",
                "ketBra", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("r0", "The first kernel", R0Formula(),
                "R^(0)(P, U) has (l, k) entry the squared Hilbert-Schmidt norm of P(|phi_k><phi_l|).",
                "R0", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("r1", "The second kernel", R1Formula(),
                "R^(1)(P, U) has (k, l) entry the Hilbert-Schmidt inner product of P(Pi_k) and P(Pi_l), with Pi_k = |phi_k><phi_k|. For the two projections above both images are Hermitian, so the inner product is real and equals the real part of the trace.",
                "R1", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("term", "One summand of the long-time average", TermFormula(),
                "For real square matrices R and S, term(R, S) is Tr(R S) minus one half of the trace of the product of the diagonal matrices carrying the diagonals of R and S.",
                "term", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("lta", "The non-resonant long-time average", LtaFormula(),
                "The long-time average of the A-OTOC under the non-resonance condition, the paper's Eq. (6), for the Hamiltonian whose eigenbasis is given by the columns of U. The sum runs over the two orders (A, A') and (A', A) of the algebra and its commutant, and D = sum_J n_J d_J is the dimension.",
                "lta", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The conjecture", ClaimFormula(),
                "The paper fixes the algebra class and asks for the algebra of that class that minimizes the long-time average for a given Hamiltonian; by the algebra-Hamiltonian duality used in its Section IV A this is the same as fixing the algebra in its distinguished basis and varying the eigenbasis U over the unitary group. The conjecture states that the least value is 1 - (sum_J d_J + sum_J n_J - r) / D, attained by the eigenbasis of product vectors in the distinguished basis. Here r is the number of sectors, d_Z in the paper.",
                "claim", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "The conjecture holds", Disp(F.Id("claim")),
                "Write the J block of phi_k as an n_J x d_J matrix C, its weight q = |C|^2 (squared Frobenius norm) and its purity p = Tr((C C^*)^2). Let F be D times one minus the long-time average. The (k, l) entry of R^(1) for the commutant projection is a sum over J of Tr(Tr_{d_J}(Pi_k) Tr_{d_J}(Pi_l)) / d_J. For any coefficients c_k this quadratic form equals the sum over J of the squared Frobenius norm of Tr_{d_J}(Y_J) divided by d_J, where Y = U diag(c) U^*; by Cauchy-Schwarz in each block this is at most the squared Frobenius norm of Y, which is the sum of |c_k|^2 because U is unitary. So that kernel lies below the identity, and the same holds for the other projection. The matching R^(0) is a sum of Gram matrices, so each cross trace Tr(R^(0) R^(1)) is at most the trace of R^(0), and the diagonal entries of R^(0) are sums of purities divided by n_J or d_J, at most the corresponding sums of q^2. With x + y - x y increasing on the unit square and q summing to 1 over J for each k and to n_J d_J over k for each J, F is at most the sum over J of ((n_J + d_J) sum_k q^2 - sum_k q^4) / (n_J d_J). For n_J + d_J = M at least 3, (M - 1) x - M x^2 + x^4 = x (1 - x) (M - 1 - x - x^2) is nonnegative on [0, 1], so the J term is at most n_J + d_J - 1; for n_J = d_J = 1, 2 x^2 - x^4 is superadditive on the simplex, so the term is at most 1. Hence F is at most sum_J (n_J + d_J - 1), which is the lower bound. At U = 1 the entries of the four kernels are indicator functions of equal first or second coordinates within a block, scaled by 1/n_J or 1/d_J, and the two cross traces equal sum_J d_J and sum_J n_J while both diagonal traces equal r; so the identity attains the bound.",
                "result", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("andreadakis-2024-algebra-otoc-long-time-minimum"),
                    ResolutionKind.Proved)),
            ObservableAlgebraOrbitLeakage()),
        []));

    private static DocumentBlock ObservableAlgebraOrbitLeakage() => new DocumentBlock.Section(
        H("Same-algebra orbit leakage (paper proofs)"),
        Blocks(
            Paragraph(Text("Write A = ⊕_i I_(m_i) ⊗ M_(n_i), where m_i is the multiplicity, n_i is the logical factor dimension"
                    + " and D = Σ_i m_i n_i. The multiplicity and logical factor dimension correspond to n_J and d_J above."
                    + " All sector dimensions are positive integers, and all traces and partial traces are unnormalized. Set"
                    + " f_A(U) = K(A, UAU*) and L_A = max_{U ∈ U(D)} f_A(U). This optimization is over the full unitary orbit"
                    + " and requires no Hamiltonian.")),
            Paragraph(Text("The orbit results below have independently reviewed paper proofs and registered Lean targets. [Library"
                    + " reference](../../../../../Library/HilbertOperators/zanardilewis2026observableleakage.md) · [Proofs and"
                    + " Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785)")),
            new DocumentBlock.Section(H("Orbit bound and coupled Choi traces"), Blocks(
                Paragraph(Text("Zanardi and Lewis give the bound L_A ≤ 1 − max{dim A, dim A′}/D² in Proposition 2. Equality holds"
                    + " exactly when the smaller-dimensional member of (A, A′) has a quasi-orthogonal unitary conjugate."
                    + " Quasi-orthogonality means that conditional expectation onto the original algebra restricts on its"
                    + " conjugate to X ↦ Tr(X)I_D/D. [Source](https://arxiv.org/abs/2612.07803v1)")),
                Paragraph(Text("For the block U_ij from sector j to sector i, define T_ij(B) = Tr_(m_i)[U_ij(I_(m_j) ⊗ B)U_ij*]. Its"
                    + " unnormalized Choi matrix J_ij has trace t_ij = ‖U_ij‖HS² and rank at most r_ij = min(m_i m_j, n_i"
                    + " n_j). The retained-weight identity is D[1 − f_A(U)] = Σ_ij ‖J_ij‖HS²/(m_i n_j). Since t_ij ≥ 0, Σ_j"
                    + " t_ij = m_i n_i and Σ_i t_ij = m_j n_j, the coupled trace bound is D(1 − L_A) ≥ min_t Σ_ij t_ij²/(m_i"
                    + " n_j r_ij), with these row and column constraints. In Choi coordinates, the block Gram criterion of Kim"
                    + " et al. requires J_ij = (m_i m_j/D)I_(n_i n_j) for every pair for a quasi-orthogonal conjugate of A."
                    + " This forces m_i ≥ n_i for every sector. [Kim et al., Theorem 4.4](https://arxiv.org/abs/2504.18741v1)")))),
            new DocumentBlock.Section(H("Universal inversion symmetry and fifth-order witnesses"), Blocks(
                Paragraph(Text("Let r ≥ 1 count the minimal central sectors, put ω_i = m_i/n_i and define Δ_X(t) = f_A(exp(tX)) − "
                    + "f_A(exp(−tX)) for X* = −X. Inversion symmetry for every U ∈ U(D) is equivalent to vanishing of the fifth "
                    + "coefficient of Δ_X for every X. Both conditions hold exactly when all ω_i are equal or when r = 2 and "
                    + "min(m_i,n_i) = 1 in both sectors. The statement about the full unitary orbit is static. The fifth "
                    + "coefficient is evaluated along one-parameter unitary paths.")),
                Paragraph(Text("Let P_i be the Hilbert–Schmidt orthogonal projection onto the i-th algebra summand and set τ_ij(U) = ‖P_i "
                    + "Ad_U P_j‖HS², with Ad_U(Y) = UYU*. Zanardi–Lewis, Appendix D, equations (D1)–(D2), give the original "
                    + "weighted-transfer identity D[f_A(U) − f_A(U*)] = Σ_ij (ω_i − ω_j)τ_ij(U). Diagonal terms cancel, so equal "
                    + "weights suffice. For B = U_ij, set Φ_B(M) = Tr_(m_i)[B(I_(m_j) ⊗ M)B*]. The orthonormal bases I_(m_i) ⊗ "
                    + "E_kl/√m_i give τ_ij(U) = ‖Φ_B‖HS²/(m_i m_j). For B = |v⟩⟨w| this equals Tr(ρ_v²)Tr(ρ_w²)/(m_i m_j), where "
                    + "ρ_v = Tr_(m_i)|v⟩⟨v| and ρ_w = Tr_(m_j)|w⟩⟨w|, also for unnormalized vectors. In particular a block "
                    + "α|v⟩⟨w| between unit product rays contributes |α|⁴/(m_i m_j).")),
                Paragraph(Text("For two sectors with min(m_i,n_i) = 1, each summand is full matrix (m_i = 1) or scalar (n_i = 1). For "
                    + "arbitrary rectangular B, two full summands give Φ_B(M) = BMB* and ‖Φ_B‖HS² = (Tr B*B)². Two scalar "
                    + "summands give Φ_B(z) = z Tr B*B with the same squared norm. In a mixed pair the maps are z ↦ z BB* and M ↦ "
                    + "Tr(B*B M), respectively, and their squared norms are Tr[(B*B)²]. Divide in every case by m_1 m_2. "
                    + "Unitarity gives U_12 U_12* = I − U_11 U_11* and U_21* U_21 = I − U_11* U_11. Since U_11 is square, these "
                    + "two Gram matrices have the same spectrum, so U_12 and U_21 have the same nonzero singular values with "
                    + "multiplicities. Each of the preceding transfer rules is a symmetric function of those values. Thus τ_12 = "
                    + "τ_21 and the weighted identity proves exact inversion symmetry for all relative sector sizes. A singleton "
                    + "may be treated either way, since its cross block has rank at most one and the two rules coincide.")),
                Paragraph(Text("For r ≥ 3 with unequal weights choose distinct sectors a,b,c containing an unequal-weight pair and a unit "
                    + "product ray in each. On these rays take the real skew-symmetric generator X_ba = x, X_cb = y, X_ac = z, "
                    + "with reversed entries negative and X zero elsewhere. Put c_ab = (ω_b − ω_a)/(m_a m_b), c_bc = (ω_c − "
                    + "ω_b)/(m_b m_c) and c_ca = (ω_a − ω_c)/(m_c m_a). The exact fifth-order witness formula is Δ_X(t) = "
                    + "(4xyz/D)(c_ab x² + c_bc y² + c_ca z²)t⁵ + O(t⁷). Indeed the forward and reverse edge amplitudes are xt + "
                    + "yz t²/2 + O(t³) and −xt + yz t²/2 + O(t³). Their fourth powers give τ_ba − τ_ab = 4x³yz t⁵/(m_a m_b) + "
                    + "O(t⁷), and cyclic summation gives the formula. At least one c is nonzero. Use (x,y,z) = (1,1,1) if c_ab + "
                    + "c_bc + c_ca ≠ 0. If the sum vanishes, set an edge amplitude with nonzero c to 2 and keep the others 1, "
                    + "making the bracket three times that c.")),
                Paragraph(Text("For two unequal-weight sectors outside the full/scalar cases, relabel so m_1,n_1 ≥ 2. Choose orthonormal "
                    + "pairs e_1,e_2 and f_1,f_2, put p = e_1 ⊗ f_1, q = e_2 ⊗ f_2, a = cos(θ)p + sin(θ)q with θ = π/8, and a "
                    + "unit product ray b in sector 2. Let Kp = q, Kq = −p, with K zero on their orthogonal complement, set B = "
                    + "|a⟩⟨b| and take X = [[K,B],[−B*,0]]. Then the second exact fifth-order witness formula is Δ_X(t) = −(ω_1 − "
                    + "ω_2)t⁵/(D m_1 m_2) + O(t⁷), whose coefficient is nonzero.")),
                Paragraph(Text("To check this coefficient, U_12(t) = tB + t²KB/2 + O(t³) and τ_21(U(t)) = τ_12(U(−t)) for U(t) = exp(tX). "
                    + "The transfer is quartic in real block coordinates, so its fifth-order difference is the first variation "
                    + "along KB. Since Ka = ∂_θa, the derivative at s = 0 of the reduced purity of a + sKa equals P′(θ), where "
                    + "P(θ) = cos⁴(θ) + sin⁴(θ) and P′(π/8) = −sin(π/2) = −1. Subtracting the two opposite first variations "
                    + "cancels the factors 1/2 and gives τ_12 − τ_21 = −t⁵/(m_1 m_2) + O(t⁷). Analyticity and oddness justify the "
                    + "O(t⁷) remainders in both witnesses. The two witnesses show that vanishing of the fifth coefficient for "
                    + "every X forces one of the symmetric types. Exact inversion symmetry makes the coefficient vanish along "
                    + "every path.")),
                Paragraph(Text("Appendix D proves universal cubic cancellation and exhibits fifth-order asymmetry. The classification "
                    + "shows that fifth order detects every failure of universal inversion symmetry. Section III.C establishes "
                    + "the full-block/scalar-block subfamily. The theorem answers the type-classification question in Section VI "
                    + "over the full unitary group. [Proof and Lean "
                    + "targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7510117227) "
                    + "· [Appendix D](https://arxiv.org/html/2612.07803v1#A4) · [Section "
                    + "VI](https://arxiv.org/html/2612.07803v1#S6)")))),
            new DocumentBlock.Section(H("Sharp abelian directional gap with one exceptional rank"), Blocks(
                Paragraph(Text("Let A = (⊕_{i=1}^k C Π_i) ⊕ C Π_B have physical sector ranks (a,…,a,b), with a,b,k positive integers and b ≠ a. "
                    + "Put D = ka+b, c = (b−a)/(Dab) and g(x) = Σ_i x_i² − (Σ_i x_i)²/k. The exact directional gap is max_{U ∈ U(D)} "
                    + "|f_A(U) − f_A(U*)| = |c| max_{x ∈ 𝒱} g(x).")),
                Paragraph(Text("Here 𝒱 consists, up to coordinate permutation, of the vectors with j entries a and all others zero, for 0 ≤ j ≤ "
                    + "min(k,⌊b/a⌋), together with, if b < ka and a does not divide b, the vector with j = ⌊b/a⌋ entries a, one entry "
                    + "b−ja and all others zero. These are exactly the vertices of P = {x ∈ [0,a]^k : Σ_i x_i ≤ b}; the budget need not "
                    + "be tight.")),
                Paragraph(Text("For the upper bound let S = ⊕_i im Π_i, B = im Π_B, V = Π_B U|_S and W = Π_S U|_B. Put X = V*V, Y = WW*, x_i = "
                    + "Tr(Π_i X) and y_i = Tr(Π_i Y). In the Hilbert–Schmidt orthonormal scalar-sector bases Π_J/√rank(Π_J), "
                    + "Zanardi–Lewis Appendix D, equation (D2), gives f_A(U) − f_A(U*) = c(Σ_i x_i² − Σ_i y_i²). Block unitarity makes "
                    + "X,Y positive contractions with equal spectra, so x,y ∈ P and Σ_i x_i = Σ_i y_i = r ≤ b. Cauchy–Schwarz bounds "
                    + "the absolute difference of the squared sums by max_P g, and convexity of g reduces this to the stated vertices.")),
                Paragraph(Text("For a maximizing vertex x, every x_i is an integer. Choose a projection Q = ⊕_i Q_i on S with rank Q_i = x_i and "
                    + "rank Q = r ≤ b. Let U_0 swap im Q with a rank-r subspace of B and fix their orthogonal complement. For L = F_k ⊗ "
                    + "I_a, with F_k the normalized Fourier matrix, U = (L ⊕ I_b)U_0 has X = Q, Y = LQL* and y_i = r/k, since every "
                    + "Fourier entry has squared modulus 1/k. Thus it attains c g(x), and U* reverses the sign.")),
                Paragraph(Text("For a = 1 the gap is (b−1)/(Db) max_{j ∈ Z, 0 ≤ j ≤ min(k,b)} j(1−j/k). In particular ranks (1,1,2) give 1/16; "
                    + "the maximum absolute odd component |(f_A(U) − f_A(U*))/2| is 1/32. For k = 1 the gap is zero. Commutant duality "
                    + "gives f_{A′}(U) = f_A(U*), so A′ = (⊕_{i=1}^k M_a) ⊕ M_b has the same absolute directional gap pointwise, with "
                    + "reversed sign. [Reviewed "
                    + "proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7510874396)")))),
            new DocumentBlock.Section(H("Sharp abelian directional gap for three sectors"), Blocks(
                Paragraph(Text("Let A = C I_a ⊕ C I_b ⊕ C I_c have three minimal central sectors of integer ranks 1 ≤ a ≤ b ≤ c. Put D = "
                    + "a+b+c, α = 1/a−1/b and β = 1/b−1/c. In the Zanardi–Lewis normalization f_A(U) = K(A, UAU*), the exact gap is "
                    + "max_{U ∈ U(D)} |f_A(U) − f_A(U*)| = (2/D) max{N,P}, where N = a(c−a)/(4c), P = a(b−a)(2c−b)²/(4bc²) when α ≥ "
                    + "β, and P = b(c−b)/(4c) when α < β. For a=b=c the gap is zero. The maximum absolute odd component |(f_A(U) − "
                    + "f_A(U*))/2| is half this gap.")),
                Paragraph(Text("Let Π_i be the physical central projections, s = (a,b,c) and t_{ji} = Tr(Π_j U Π_i U*), with unnormalized "
                    + "trace. The Hilbert–Schmidt orthonormal scalar-sector basis Π_i/√s_i and Appendix D give D[f_A(U) − f_A(U*)] = "
                    + "Σ_{i,j}(1/s_i−1/s_j)t_{ji}². The row and column margins are s. Balancing them gives d = t_{21}−t_{12} = "
                    + "t_{32}−t_{23} = t_{13}−t_{31}. Replacing U by U* transposes t and reverses the sign, so take d ≥ 0. Set "
                    + "x=t_{12}, y=t_{23}, z=t_{31}. Then x,y,z ≥ 0, 0 ≤ d ≤ a, x+z+d ≤ a, x+y+d ≤ b and y+z+d ≤ c. The d² terms "
                    + "cancel around the cycle 1→2→3→1, leaving D[f_A(U) − f_A(U*)] = 2d[αx+βy−(α+β)z].")),
                Paragraph(Text("At fixed d, the negative of d[αx+βy−(α+β)z] is maximized at x=y=0, z=a−d. Its maximum over d is (α+β)a²/4 = N. "
                    + "For the positive sign, setting z=0 improves the objective and preserves feasibility. If α ≥ β, αx+βy ≤ "
                    + "(α−β)(a−d)+β(b−d), with equality at x=a−d, y=b−a. If α < β, αx+βy ≤ β(b−d), with equality at x=0, y=b−d. Thus "
                    + "the positive branch is Q(d) = d[α(a−d)+β(b−a)] for α ≥ β and Q(d) = βd(b−d) for α < β. For α ≥ β and α>0 its "
                    + "vertex is d=a(1−b/(2c)). For α < β, b<2ac/(a+c)≤2a puts the vertex d=b/2 in [0,a]. These give P. This proves "
                    + "the upper bound by relaxing to nonnegative overlap matrices with the stated margins.")),
                Paragraph(Text("On one ray in each sector, in order (1,2,3), use the real orthogonal matrix W(u) = "
                    + "[[−√(1−u),0,√u],[√u,0,√(1−u)],[0,1,0]], with 0 ≤ u ≤ 1. It has imbalance u and reverse overlap 1−u only on "
                    + "edge 2→3. Cyclic relabeling moves that reverse overlap to either other edge and preserves orientation. Direct "
                    + "sums on disjoint rays add overlap matrices. A two-ray swap contributes one overlap in each direction and zero "
                    + "imbalance. Fix all unused rays.")),
                Paragraph(Text("For every d ∈ [0,a], realize the negative branch with a disjoint triples of strength u=d/a and reverse overlap "
                    + "on edge 3→1. For the positive branch with α ≥ β, use a triples of strength d/a with reverse overlap on edge "
                    + "1→2, then b−a swaps between sectors 2 and 3. For α < β and d>0, take n=⌈d⌉ triples of strength d/n with "
                    + "reverse overlap on edge 2→3 and b−n swaps between sectors 2 and 3, giving x=z=0 and y=n(1−d/n)+b−n=b−d. At d=0 "
                    + "use b swaps and no triples. The first construction uses a rays per sector, the second uses (a,b,b), and the "
                    + "third uses (n,b,b), with n≤a≤b≤c. Thus actual real orthogonal matrices attain both sign extrema of the "
                    + "relaxation, proving sharpness.")),
                Paragraph(Text("Ranks (1,1,2) give 1/16 for either sign. For (1,2,3) the positive and negative branches give 2/27 and 1/18, so "
                    + "the sharp gap is 2/27. The cases a=b or b=c agree with the exceptional-rank family. Commutant duality "
                    + "f_{A′}(U)=f_A(U*) gives the same absolute gap for A′ = M_a ⊕ M_b ⊕ M_c. This is a static full-unitary-orbit "
                    + "theorem, and the general many-sector optimum remains separate. [Three-sector "
                    + "proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7511326579) · "
                    + "[Appendix D](https://arxiv.org/html/2612.07803v1#A4)")))),
            new DocumentBlock.Section(H("Sharp tensor–scalar directional gaps in two ranges"), Blocks(
                Paragraph(Text("Let A = (I_m ⊗ M_n) ⊕ C I_b act on C^(mn+b), with positive integers m,n,b, unnormalized traces and f_A(U) = "
                    + "K(A, UAU*). Put D = mn+b, C = |m/n−b|/(Dmb) and Δ_A = max_{U ∈ U(D)} |f_A(U) − f_A(U*)|. For an integer 0 ≤ "
                    + "r ≤ mn write r = qm+s with 0 ≤ s < m and define G(r) = qm²+s². The sharp values are Δ_A = C max_{r ∈ Z, 0 ≤ "
                    + "r ≤ min(b,mn)} [G(r)−r²/n] when m ≥ n, and Δ_A = C[G(b)−b/m] when mb ≤ n. Both formulas include zero cases. "
                    + "[Reviewed "
                    + "proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7511646904)")),
                Paragraph(Text("Write X = U_12 U_12* and Y = U_21* U_21 on C^m ⊗ C^n. Unitarity gives X = I−U_11 U_11* and Y = I−U_11* U_11,"
                    + " so X,Y are positive contractions of rank at most K = min(b,mn) with a common spectrum. The Hilbert–Schmidt "
                    + "orthonormal algebra generators (I_m/√m) ⊗ E_pq and I_b/√b give τ_12 = Tr[(Tr_m X)²]/(mb) and τ_21 = Tr[(Tr_m"
                    + " Y)²]/(mb). Appendix D therefore gives f_A(U)−f_A(U*) = (m/n−b)[Tr[(Tr_m X)²]−Tr[(Tr_m Y)²]]/(Dmb). "
                    + "[Transfer identity](https://arxiv.org/html/2612.07803v1#A4)")),
                Paragraph(Text("Every such pair with a common spectrum is realizable. For a diagonal effect Λ with positive eigenvalues λ_i "
                    + "≤ 1, pair each eigenvector with a distinct scalar-sector ray using [[√(1−λ_i),√λ_i],[−√λ_i,√(1−λ_i)]], and "
                    + "extend by identity to obtain U_0. For arbitrary tensor-sector unitaries L,V, the unitary U = (L ⊕ I_b)U_0(V*"
                    + " ⊕ I_b) has X = LΛL* and Y = VΛV*. This includes λ_i = 1 and the zero effect. Thus the two marginal purity "
                    + "extrema at each fixed spectrum are simultaneously attainable in one unitary.")),
                Paragraph(Text("Order the common spectrum λ_1 ≥ ⋯ ≥ λ_(mn) ≥ 0, with λ_i ≤ 1 and λ_i = 0 for i > K. Put g_j = "
                    + "Σ_{i=(j−1)m+1}^{jm} λ_i for 1 ≤ j ≤ n. Ky Fan applied to I_m ⊗ Q for a rank-t logical spectral projector Q "
                    + "gives Σ_{j=1}^t eig_j(Tr_m X) ≤ Σ_{i=1}^{mt} λ_i. Hence the logical spectrum is majorized by (g_j), and its "
                    + "maximum purity is Σ_j g_j². Assigning each consecutive group to one logical product-basis vector attains "
                    + "this bound. This reuses the standard partial-trace spectrum inequality. [Rastegin, Section IV, equation "
                    + "(28)](https://arxiv.org/abs/0912.5149v2) · [Repository grouped-spectrum "
                    + "context](https://github.com/the-omega-institute/trureturing-requests/issues/1790)")),
                Paragraph(Text("For every m ≥ n the mn vectors v_(a,k) = n^(−1/2) Σ_{s=0}^{n−1} exp(2πiks/n)e_((a+s) mod m) ⊗ f_s, with 0 ≤ "
                    + "a < m and 0 ≤ k < n, form an orthonormal basis. The logical inner product forces equal s, and the "
                    + "multiplicity inner product then forces equal a. Character orthogonality distinguishes k. Each vector has "
                    + "logical marginal I_n/n because its multiplicity labels are distinct. Assigning any prescribed spectrum to "
                    + "this rectangular maximally entangled basis attains the minimum purity (Σ_i λ_i)²/n.")),
                Paragraph(Text("For m ≥ n the fixed-spectrum purity gap is F(λ) = Σ_j g_j²−(Σ_i λ_i)²/n. This is the squared norm of the "
                    + "group-sum vector projected off the constant vector, so it is convex. Every feasible sorted spectrum is a "
                    + "convex combination of prefixes of r ones and zeros elsewhere, with weights λ_r−λ_(r+1) for 1 ≤ r ≤ K and "
                    + "1−λ_1 at the zero prefix, taking λ_(K+1) = 0. Convexity reduces the maximum to these finitely many ranks. "
                    + "Their values are G(r)−r²/n, proving the first formula.")),
                Paragraph(Text("For mb ≤ n, write ρ_i = Tr_m |v_i⟩⟨v_i| for orthonormal eigenvectors of an effect. Each ρ_i has trace one "
                    + "and rank at most m, so Tr(ρ_i²) ≥ 1/m. Positivity gives Tr(ρ_iρ_j) ≥ 0, yielding minimum purity at least Σ_i"
                    + " λ_i²/m. For rank r ≤ b, choose v_i = m^(−1/2) Σ_{a=0}^{m−1} e_a ⊗ f_(im+a), with 0 ≤ i < r. Their disjoint "
                    + "m-dimensional logical supports fit because rm ≤ bm ≤ n, and their marginals are the corresponding support "
                    + "projections divided by m. This attains the lower bound. The fixed-spectrum purity gap is Σ_j g_j²−Σ_i "
                    + "λ_i²/m. Its diagonal coefficients are 1−1/m and its within-group cross coefficients are positive. It is "
                    + "coordinatewise nondecreasing for nonnegative λ, so b ones attain G(b)−b/m and prove the second formula.")),
                Paragraph(Text("For b = 1 the sharp value is C(1−1/min(m,n)) for all positive m,n. These are static optimizations over the full "
                    + "unitary group, with independent paper proofs. The displayed two-range formulas assert sharp values in their "
                    + "stated ranges. The all-dimensions extension below also covers m < n < mb. Lean formalization remains a target "
                    + "and publication priority remains unestablished. [Proof and "
                    + "scope](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7511646904)")),
                Paragraph(Text("**All dimensions and a least marginal spectrum.** Put p(X) = Tr[(Tr_m X)²] and F_m(n,r) = min{p(P) : P is a "
                    + "rank-r orthogonal projection on C^m ⊗ C^n}. For all positive integers m,n,b the exact directional gap is Δ_A = C"
                    + " max_{r ∈ Z, 0 ≤ r ≤ K} [G(r)−F_m(n,r)], where K=min(b,mn). The finite formula for F_m and an attaining spectrum"
                    + " are proved below. The source input is the transfer identity in [Zanardi–Lewis, Appendix D, equations "
                    + "(D1)–(D2)](https://arxiv.org/html/2612.07803v1#A4), specialized above. The full-block maximum of f_A in "
                    + "Proposition 3, proved in Appendix C, is a distinct optimization.")),
                Paragraph(Text("To reduce to projections in every dimension, first put the first effect in its product-basis purity maximizer "
                    + "above. Fix that placement and an orthonormal eigenbasis v_i for the second effect, padding the common eigenvalue"
                    + " list to length K. Vary its coordinates t_i independently in [0,1], with all other eigenvalues zero. For the "
                    + "fixed product groups B and ρ_i=Tr_m |v_i⟩⟨v_i| the difference is Σ_B(Σ_{i∈B}t_i)²−Σ_{i,j}t_i t_j Tr(ρ_iρ_j). Its"
                    + " t_i² coefficient is 1−Tr(ρ_i²)≥0, since ρ_i is a density matrix. Holding the other coordinates fixed, replace "
                    + "t_i by an endpoint with no decrease. After all coordinates are rounded, both effects are rank-r projections for "
                    + "some r≤K, with the same common spectrum in their original bases. Their difference is at most G(r)−F_m(n,r). "
                    + "Conversely, the independent-basis unitary realization above simultaneously attains the product maximum G(r) and "
                    + "a minimizing projection, proving the finite-rank formula, including C=0. For m=1, F_1(n,r)=r=G(r), so Δ_A=0.")),
                Paragraph(Text("For m≥2 let E_m(r,n) mean that a rank-r projection has scalar logical marginal (r/n)I_n. For r>0, write P=VV* "
                    + "with isometry V:C^r→C^m⊗C^n and blocks A_i of size n×r. Then E_m(r,n) is equivalent to Σ_i A_i*A_i=I_r and Σ_i "
                    + "A_i A_i*=(r/n)I_n. The scaled adjoints B_i=√(n/r)A_i* give E_m(r,n) iff E_m(n,r). Separately, complementing P "
                    + "gives E_m(r,n) iff E_m(mn−r,n). Combining these operations gives E_m(r,n) iff E_m(mr−n,r) when 0<n≤mr. If n>mr, "
                    + "feasibility fails because rank(Tr_m P)≤mr. The zero projection gives E_m(0,n). At n=mr, take A_i=J_i/√m for the "
                    + "embeddings J_i:C^r→C^(mr) into m disjoint coordinate blocks; this proves feasibility at that endpoint.")),
                Paragraph(Text("Here is a constructive sufficient interval. Suppose n≥r≥1 and 1≤n/r≤m−1. Partition [0,r] into r row intervals of"
                    + " length 1 and n column intervals of length r/n. Make a bipartite edge of weight equal to each positive "
                    + "intersection length. Every column meets at most two rows, and every row meets at most ⌈n/r⌉+1≤m columns. König's"
                    + " bipartite edge-coloring theorem partitions the edges into at most m matchings. For each color i put the square "
                    + "roots of its weights in the corresponding entries of A_i, zero elsewhere. A matching has at most one entry in "
                    + "each row and column, so both Gram matrices are diagonal. The row sums 1 and column sums r/n give precisely the "
                    + "two block-isometry equations.")),
                Paragraph(Text("This construction and a terminating descent classify all positive integer pairs. Exchange r,n first so that n≥r,"
                    + " and put Q_m(r,n)=r²+n²−mrn. If n>(m−1)r but n<mr, the reflection T(r,n)=(mr−n,r) preserves Q_m and has "
                    + "0<mr−n<r, with its second coordinate larger than its first. Repeat. The positive first coordinate strictly "
                    + "decreases, so the process must reach either the sufficient interval or n≥mr. On the sufficient interval Q_m≤0, "
                    + "whereas at n≥mr it is positive. Thus Q_m≤0 always reaches the construction. If Q_m>0 it must reach n≥mr, "
                    + "succeeding exactly at n=mr and failing at n>mr by the rank obstruction. Inverting T from the feasible endpoint "
                    + "(c,mc) produces exactly c(L_j,L_(j+1)), j≥1, with L_0=0, L_1=1 and L_(j+1)=mL_j−L_(j−1). This proves both "
                    + "necessity and sufficiency in the positive-Q_m cases with n≥r.")),
                Paragraph(Text("Set α=2/(m+√(m²−4)) and x_j=L_j/L_(j+1) for j≥0. The recurrence gives L_(j+1)²−L_jL_(j+2)=1, so the x_j increase"
                    + " strictly from x_0=0. The relation x_(j+1)=1/(m−x_j) keeps them below α and gives limit α. For m=2, L_j=j and "
                    + "α=1. Since Q_m≤0 is equivalent to α≤r/n≤m−α, the descent, exchange and complement show that, for every integral "
                    + "pair with 0≤r≤mn, E_m(r,n) holds exactly when r/n belongs to {x_j:j≥0} ∪ [α,m−α] ∪ {m−x_j:j≥0}. The exceptional "
                    + "pairs are the multiples just constructed (the determinant identity makes adjacent L_j coprime), and every "
                    + "integral central pair follows from the descent. In particular there is no feasible slope strictly between "
                    + "consecutive x_j and x_(j+1).")),
                Paragraph(Text("The exact purity formula is as follows. Put μ=r/n. One has F_m(n,0)=0. In the central interval α≤μ≤m−α, "
                    + "F_m(n,r)=r²/n. For 0<μ<α, choose consecutive x=x_j≤μ≤y=x_(j+1); then F_m(n,r)=n[(x+y)μ−xy]=r²/n+n(μ−x)(y−μ). For"
                    + " μ>m−α, use F_m(n,r)=m²n−2m(mn−r)+F_m(n,mn−r). The central lower bound is Cauchy–Schwarz and its equality case "
                    + "is E_m(r,n). The high formula follows from Tr_m(I−P)=mI_n−Tr_m P. These formulas include μ=m by complementing "
                    + "rank zero.")),
                Paragraph(Text("For the low-interval lower bound, a purity minimizer exists on the compact rank-r projection orbit. Set S=Tr_m P"
                    + " and vary P(t)=exp(itH)P exp(−itH) for every Hermitian H. Differentiation gives 0=2i Tr([P,I_m⊗S]H), hence "
                    + "[P,I_m⊗S]=0. On each logical eigenspace of S of dimension n_ν and eigenvalue t_ν, P restricts to a projection of"
                    + " integer rank r_ν with marginal t_ν I_(n_ν), so t_ν=r_ν/n_ν is a feasible slope in [0,m]. None lies in (x,y). "
                    + "Consequently t_ν²≥(x+y)t_ν−xy, and summing with weights n_ν, using Σ_ν n_ν=n and Σ_ν n_νt_ν=r, proves the "
                    + "claimed lower bound.")),
                Paragraph(Text("For exact attainment in the low interval, the determinant identity gives "
                    + "(r,n)=c(L_j,L_(j+1))+e(L_(j+1),L_(j+2)), with integers c=L_(j+1)n−L_(j+2)r≥0 and e=L_(j+1)r−L_jn≥0; the "
                    + "inequalities are exactly x≤μ≤y. Take c copies of a balanced projection of parameters (L_j,L_(j+1)) and e copies "
                    + "of one of parameters (L_(j+1),L_(j+2)), in orthogonal logical subspaces with the same multiplicity factor C^m. "
                    + "The resulting marginal has n_x=cL_(j+1) entries x and n_y=eL_(j+2) entries y, so equality holds. For j=0 the "
                    + "first block is the zero projection on logical dimension one. Boundary cases have one coefficient zero. Thus "
                    + "every formula has a finite exact witness from the interval construction and inverse reflections. The sign of Q_m"
                    + " decides central membership, and integer cross-products locate the low intervals.")),
                Paragraph(Text("Define β* to be the decreasing rearrangement of this two-slope marginal in the low interval, the constant vector"
                    + " (μ,…,μ) in the central interval, and the zero vector at rank zero. In the high interval use the decreasing "
                    + "rearrangement of m−β* for rank mn−r. For m=1 use r ones and n−r zeros. Then β* is majorized by the marginal "
                    + "spectrum β of every rank-r projection: β*≺β. Here majorization means equal total sum and no larger sum of the k "
                    + "largest entries for every 1≤k<n. In particular the same explicitly constructed projection minimizes every convex"
                    + " spectral sum and maximizes every Schur-concave function of the marginal spectrum.")),
                Paragraph(Text("To prove the low-interval majorization claim, let g be any C^1 strictly convex function near [0,m] whose "
                    + "derivative is strictly increasing. Choose a rank-r projection minimizing Tr g(S). The first variation is "
                    + "Tr(g′(S)δS), so stationarity gives [P,I_m⊗g′(S)]=0. Injectivity of g′ on [0,m] gives [P,I_m⊗S]=0, and each "
                    + "marginal eigenvalue is therefore a feasible scalar slope as before. Let ℓ interpolate g at x,y. Convexity gives "
                    + "g(t)≥ℓ(t) outside (x,y), which contains no feasible slope. Hence Tr g(S)≥nℓ(μ), with equality at β*. For every "
                    + "real h, apply this to g_ε(t)=(t−h+√((t−h)²+ε²))/2+εt² and let ε↓0. Uniform convergence on [0,m] gives "
                    + "Σ_i(β*_i−h)_+≤Σ_i(β_i−h)_+ for all h. Together with the common trace r, the positive-part characterization "
                    + "proves β*≺β. The central case is majorization by a constant vector. Complementation preserves majorization, "
                    + "since the largest-k inequalities for m−β are the smallest-k inequalities for β with the common sum subtracted. "
                    + "For m=1 every feasible marginal has the same projection spectrum. This proves the assertion in all dimensions.")),
                Paragraph(Text("For r>0, the density matrix P/r has logical marginal spectrum β/r. Its largest von Neumann entropy is S_max=log "
                    + "n−D_min, and its smallest relative entropy to I_n/n is D_min=Σ_i (β*_i/r)log(nβ*_i/r), with natural logarithms "
                    + "and 0log0=0. In the low interval this is (n_x x/r)log(n·x/r)+(n_y y/r)log(n·y/r). Majorization and Schur "
                    + "concavity prove optimality, also for every other Schur-concave marginal entropy. Strict convexity of t log t "
                    + "gives D_min=0 exactly when E_m(r,n) holds, and a strictly positive defect otherwise. For the partial-trace "
                    + "observation with global reference I_(mn)/(mn), the global relative entropy is log(mn/r). Thus the largest "
                    + "data-processing defect at this rank is log(mn/r)−D_min, attained at β*. Both relative entropies depend only on "
                    + "the states and the observation map.")),
                Paragraph(Text("For example, (m,n,b)=(2,5,3) has K=3 and C=1/30. Ranks 0,1,2,3 give G(r)−F_2(5,r)=0,1/2,3,19/6. At rank three, "
                    + "(3,5)=(1,2)+(2,3), so β* has two entries 1/2 and three entries 2/3 and F_2(5,3)=11/6. Thus the sharp directional"
                    + " gap is 19/180, attained by the common-spectrum unitary construction.")),
                Paragraph(Text("Li–Poon–Wang determine minimum rank with prescribed marginals and the corresponding channel Choi ranks. [Theorem"
                    + " 2.5, Algorithm 2.9 and Proposition 3.2](https://doi.org/10.13001/1081-3810.3654) Indeed Φ(B)=Σ_i A_i B A_i* is "
                    + "trace preserving and satisfies Φ(I_r/r)=I_n/n with Choi rank at most m. Conversely, pad any such channel's Kraus"
                    + " list to m entries to recover the block isometry. Their algorithm decides E_m(r,n). Derksen–Makam give the "
                    + "equivalent positive-rank criterion Q_m≤0 or Q_m=gcd(r,n)² via Kronecker polystability. Gesmundo–Lysikov–Steffan "
                    + "give the adjacent-integer decomposition and determinant identity used above. [Derksen–Makam, Theorem 1.2 and "
                    + "Proposition 6.1](https://arxiv.org/abs/2007.10206) · [Gesmundo–Lysikov–Steffan v2, Section 2.2, Lemmas "
                    + "2.5–2.6](https://arxiv.org/pdf/2212.09794v2) The argument here evaluates the projection purity and least "
                    + "marginal spectrum by reflection, stationarity and adjacent feasible slopes, then transfers the result to the "
                    + "directional gap. Publication priority for these explicit formulas remains provisional. Lean formalization is "
                    + "registered as a follow-up. [Arithmetic proof and least-spectrum "
                    + "corollary](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7513162835)")))),
            new DocumentBlock.Section(H("A common-divisor construction"), Blocks(
                Paragraph(Text("If every m_i has a common divisor h ≥ max_i n_i, write m_i = h k_i and N = Σ_i k_i n_i. Identify the"
                    + " space with C^h ⊗ C^N, apply a clock controlled by the input logical index, the normalized Fourier"
                    + " matrix F_N on the second factor, then a shift controlled by the output logical index. In each sector"
                    + " pair, distinct Weyl labels make the realigned columns orthogonal with common squared norm k_i k_j h/N"
                    + " = m_i m_j/D. Thus all required Choi matrices are realized simultaneously and the dimension bound is"
                    + " attained. This includes a single sector with m ≥ n and a common multiplicity at least max_i n_i. The"
                    + " construction uses the controlled Weyl and Fourier method. [Petz, Theorem 4 and Example"
                    + " 5](https://arxiv.org/abs/quant-ph/0610189)")))),
            new DocumentBlock.Section(H("A five-dimensional obstruction and the exact orbit maximum"), Blocks(
                Paragraph(Text("For A = (I_2 ⊗ M_2) ⊕ C on C^5, every sector satisfies m_i ≥ n_i and the orbit maximum is strictly"
                    + " below 4/5. At putative saturation, the scalar block has modulus 1/√5 and the normalized boundary"
                    + " vectors are maximally entangled. Local basis changes align them with one Bell vector. Unitarity makes"
                    + " the 4-by-4 block scalar on that vector and unitary on its complement. Local rotations and a two-sided"
                    + " real orthogonal decomposition reduce it to Pauli-vector eigenvalues λ_0, λ_1, λ_2, λ_3 with |λ_0| ="
                    + " 1/√5 and |λ_1| = |λ_2| = |λ_3| = 1. Flatness of their four-character Fourier transform forces |Re(λ_i"
                    + " conjugate(λ_j))| ≤ 1/√5 for distinct i,j ∈ {1,2,3}. Their real Gram matrix has rank at most two and"
                    + " squared Frobenius norm at least 9/2, while these bounds give at most 21/5. This contradiction and"
                    + " compactness give the strict orbit gap.")),
                Paragraph(Text("The exact unrestricted maximum is L_A = 1 − (21 − 8r_∗ − 6r_∗² + 25r_∗⁴)/80 = (59 + 6r_∗ + 3r_∗²)/80 ≈"
                    + " 0.7869340924611455, where r_∗ is the unique positive root of 25r³ − 3r − 2 = 0. An attaining unitary uses"
                    + " eigenvalues 1, i, −i on the three remaining Pauli vectors and the real orthogonal block [[r_∗, √(1 − r_∗²)],"
                    + " [√(1 − r_∗²), −r_∗]] on the Bell vector and scalar sector. Every maximizer has scalar amplitude r_∗ and both"
                    + " normalized defect vectors maximally entangled. [Full unrestricted proof, companion identity and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7505168628)")),
                Paragraph(Text("For the variational proof, let r = |U_22|, c = 5[1 − f_A(U)], δ = 1 − r² and s = 2 − C_u² − C_v², with"
                    + " C_u,C_v the two defect concurrences. The Choi identity is 4(c − 1) = (25/4)(r² − 1/5)² + F(T), where F(T) ="
                    + " d_0(T) + δ²s and d_0 is the large-block realignment purity excess. Diagonalize the unitary polar factor V by"
                    + " local SO(4) rotations in a magic basis, keeping the defect vector arbitrary, and compare T with its four"
                    + " Bell coordinate defects T_j at the same V and r. Hodge-star mixed-determinant control and a trace covariance"
                    + " estimate give F(T) ≥ min_j d_0(T_j) + (1 − r)²(3r − 1)(r + 3)s/4. For r ≥ 1/3 the comparison reduces the"
                    + " optimum to the Bell class. The phase bound for r ≥ 7/20 and strict bounds for smaller amplitudes then"
                    + " give the maximum. The"
                    + " coefficient is positive at r_∗, forcing both defects to be Bell. The proof includes the polar extension at"
                    + " r=0 and decoupled endpoint at r=1. [Library proof"
                    + " outline](../../../../../Library/HilbertOperators/zanardilewis2026observableleakage.md#a-five-dimensional-obstruction-and-the-exact-orbit-maximum)"
                    + " · [Bell-phase"
                    + " proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7505070430)")))),
            new DocumentBlock.Section(H("Observation fibers and record capacity at the five-dimensional maximum"), Blocks(
                Paragraph(Text("For A = (I_2 ⊗ M_2) ⊕ C and B = UAU* at every global maximizer, E_A restricted to B has Hilbert–Schmidt"
                    + " singular spectrum 1, (5r_∗² − 1)/4, (1 − r_∗)/2, 0, 0. Equality in the Bell-phase bound leaves one nonzero"
                    + " logical overlap, so the logical block has rank one. Either hidden Pauli axis gives two orthogonal states"
                    + " with the same A record and an observation fiber of trace-distance diameter one. The axes are those of the"
                    + " Bell normal form and must be transported back by the right local normalizer for the original U. [Observation"
                    + " proof and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506020383)")),
                Paragraph(Text("For logical-qubit encoding in the large sector of B with maximally mixed multiplicity register, put p = (3 +"
                    + " r_∗²)/4, q = 1 − p and γ = (1 − r_∗)/(2p). In visible Pauli coordinates the record is [p((I_2/2) ⊗ (I_2 + γ"
                    + " x_∥ σ_visible)/2)] ⊕ q. The commuting outputs give a binary symmetric channel with crossover (1 − γ)/2 and"
                    + " an independent erasure of probability q. Its exact classical capacity is p[1 − h_2((1 − γ)/2)] ≈ 0.05097134"
                    + " bits per use, with h_2 the binary entropy in bits. Data processing bounds joint encodings on tensor powers,"
                    + " and product uniform-sign codes attain the bound. [Observation proof and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506020383)")),
                Paragraph(Text("For either hidden Pauli state, D(ρ ∥ E_Aρ) = h(q) + (1 − 2q) log 2 in nats, with h the binary entropy using"
                    + " natural logarithms. The capacity is a deduction from the audited spectrum under the stated encoding"
                    + " restriction. The registered Lean targets are the overlap spectrum and the induced logical observation"
                    + " channel. [Library"
                    + " derivation](../../../../../Library/HilbertOperators/zanardilewis2026observableleakage.md#observation-fibers-and-record-capacity-at-the-five-dimensional-maximum)"
                    + " · [Observation proof and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506020383)")))),
            new DocumentBlock.Section(H("Sharp observation stability near the five-dimensional maximum"), Blocks(
                Paragraph(Text("For the same A = (I_2 ⊗ M_2) ⊕ C, use Hilbert–Schmidt orthonormal F_0 = I_4/2 ⊕ 0, F_j = (I_2 ⊗ σ_j)/2 ⊕ 0 for"
                    + " j=1,2,3 and F_4 = 0_4 ⊕ 1. Set M_ab(U) = Tr(F_a U F_b U*), L = M_{1:3,1:3}, J = M_{0:4,1:3} and Δ = L_A −"
                    + " f_A(U), so ‖M‖F² = 5[1 − f_A(U)]. For sufficiently small Δ there is a maximizer U_* with ‖U − U_*‖HS = O(√Δ)."
                    + " Thus every singular value approaches its maximizing value at this rate. The hidden logical plane transported"
                    + " from U_* has O(√Δ) record differences in the full output, including the center. The same rate holds in trace"
                    + " distance and bounds every measurement’s total-variation distance. The exponent 1/2 is sharp for both hidden"
                    + " gains. [Audited stability"
                    + " proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506328062)")),
                Paragraph(Text("Put r = r_∗ and β = (r² + 4r − 1)/(2(1 + r)²). In decreasing singular-value order, limsup_{Δ→0, Δ>0} s_4(M)/√Δ ="
                    + " √(5(1/β + 2))/2 and limsup_{Δ→0, Δ>0} s_5(M)/√Δ = √(5/β)/2. The identical constants apply respectively to s_2"
                    + " and s_3 of L and J. These are separate optimizations over the full unitary orbit. The second attaining family"
                    + " gives both hidden gains the smaller coefficient. [Audited leading"
                    + " constants](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506612884)")),
                Paragraph(Text("The positive concurrence penalty and uniform Bell phase Hessian control all offsets by O(√Δ) after local"
                    + " normalizers. Write the rounded Bell block as diag(r(U), exp(iα), i exp(iθ_2), −i exp(iθ_3)), where r(U) is the"
                    + " scalar modulus. Let a_j,b_j be the real left and right defect angles generated by G_j = |0⟩⟨j| + |j⟩⟨0| in magic"
                    + " coordinates, extended by zero on the scalar sector, with U=exp(iΣ_j a_jG_j) U_B exp(−iΣ_j b_jG_j). Set m = (θ_2"
                    + " + θ_3)/2, n = (θ_2 − θ_3)/2, X = α − (1 − r)m, Y = (1 + r)n and Z = (1 + r)(b_1 − a_1). The first-order hidden"
                    + " kernel compression is H = [[−X−Y, Z], [Z, X−Y]]/2. For J the center imbalance e = (F_0 − 2F_4)/√5 contributes"
                    + " the row w = √5(1 − r²)(−b_2,b_3)/2. The identity row has zero derivative. The cost satisfies βY² + (X² + Z²)/2 +"
                    + " ‖w‖² ≤ 5Δ + O(Δ^(3/2)), and singular-value errors are O(Δ). These bounds give the stated constants, including"
                    + " the central response.")),
                Paragraph(Text("Bell phase paths attain both coefficients with r(U)=r, α=0 and all a_j=b_j=0. Choose (X,Y)=(2t,t/β) for the"
                    + " larger coefficient and (X,Y)=(0,t) for the smaller, using m=−X/(1−r), n=Y/(1+r), θ_2=m+n and θ_3=m−n as t→0."
                    + " Complete each block by the Bell/scalar rotation [[r, √(1−r²)], [√(1−r²), −r]]. [Proofs and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506612884)")))),
            new DocumentBlock.Section(H("Single-use Holevo information on the least-visible logical plane"), Blocks(
                Paragraph(Text("Use the encoding ρ_x = U[((I_2/2) ⊗ (I_2 + x⋅σ)/2) ⊕ 0]U*, with ‖x‖≤1 and maximally mixed multiplicity register."
                    + " For a real two-plane P in logical Bloch space, let C_P(U) be the supremum of single-use Holevo information in"
                    + " bits over finite ensembles in its unit disk, and set C_hidden(U) = min_P C_P(U). With p=(3+r²)/4 and q=1−p, the"
                    + " sharp result is C_hidden(U)=O(Δ) and limsup_{Δ→0, Δ>0} C_hidden(U)/Δ = 5(1/β + 2)/(8p ln 2) ≈ 5.95121652708."
                    + " This optimizes the least-visible plane for each U under the stated encoding and finite single-use ensemble"
                    + " convention. [Audited"
                    + " deduction](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506612884)")),
                Paragraph(Text("Write E_Aρ_x = σ_U + D_Ux, where D_U has matrix J/2. At an optimum σ_* = (pI_4/4) ⊕ q, giving a common positive"
                    + " spectral floor nearby. Let 𝒢_U be the positive Hilbert–Schmidt operator with BKM quadratic form G_U(H) = Tr[H (D"
                    + " log)(σ_U)[H]], and put S_U = 𝒢_U^(1/2)D_U. Reuse"
                    + " `D5/S3/Quantum/Divergence/UmegakiBKMPath.relativeEntropy_eq_integral_bkm` with A=σ_U+H, B=σ_U and Tr H=0. Its"
                    + " trace correction vanishes, and its (1−t)-weighted integral gives D_nat(σ_U+H ∥ σ_U) = G_U(H)/2 + O(‖H‖HS³)"
                    + " uniformly. The ensemble relative-entropy identity gives the corresponding BKM variance divided by 2 ln 2, with"
                    + " error uniform in ensemble cardinality. Uniform antipodal pairs attain its leading term. Pinsker forces"
                    + " minimizing planes to have ‖D_U restricted to P‖ = O(√Δ), so minimax yields C_hidden(U) = s_2(S_U)²/(2 ln 2) +"
                    + " O(Δ^(3/2)), where s_2 is the second largest of three singular values.")),
                Paragraph(Text("At σ_* the logical BKM weight is 4/p and G_*(e)=4/(5pq). Choose the central output axis along 𝒢_*^(1/2)e"
                    + " normalized to unit length. The linear hidden block is the vertical stack of H and w/√(5q), scaled by p^(−1/2),"
                    + " with an additional zero row. Let Q be H stacked over u=w/√(5q). Its cost is bounded by βY² + (X² + Z²)/2 +"
                    + " 5q‖u‖² ≤ 5Δ + O(Δ^(3/2)). For k=(1/β + 2)/4, 5qk>1 follows from 25r³−3r−2=0. Hence ‖Q‖op² ≤ k[βY² + (X² + Z²)/2"
                    + " + 5q‖u‖²]. The first Bell phase path above attains the coefficient. These independently audited paper deductions"
                    + " have Lean targets for the quadratic overlap expansion, kernel perturbation and BKM minimax reduction. [Proofs"
                    + " and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7506612884)")))),
            new DocumentBlock.Section(H("The reciprocal-sector orbit maximum"), Blocks(
                Paragraph(Text("For k copies each of the sector types (p,q) and (q,p), with integers k ≥ 1 and 1 ≤ p ≤ q, D = 2kpq and"
                    + " the exact maximum is L_A = 1 − (p² + q²)/[kp²(p² + 3q²)]. In particular, (2,3),(3,2) on C^12 gives"
                    + " 111/124. The dimension bound is attained exactly when p = q.")),
                Paragraph(Text("The coupled trace problem reduces to minimizing 2(q/p)x² + (q/p + p/q)(1 − x)² on [0,1], with"
                    + " minimizer x = (p² + q²)/(p² + 3q²). Let S swap C^q ⊗ C^p with C^p ⊗ C^q, and choose W on C^q ⊗ C^p by"
                    + " the controlled-clock, Fourier and controlled-shift construction, with realigned Gram matrix (q/p)I."
                    + " The two-sector unitary has diagonal blocks √x SWS* and √x W*, and off-diagonal blocks √(1 − x)S and"
                    + " −√(1 − x)S*. Its four Choi matrices have flat nonzero spectra at maximal rank and attain the trace"
                    + " bound. A Fourier matrix on the k-copy index spreads the traces uniformly while preserving equality."
                    + " The general classification of orbit saturation and the general orbit maximum remain open.")))),
            new DocumentBlock.Section(H("Exact maxima with a scalar sector"), Blocks(
                Paragraph(Text("For A = (I_m ⊗ M_n) ⊕ C I_b, put D = mn+b and L = nb(1+m²)+m³(n²+1). For positive integers m,n,b with b ≥"
                    + " mn, the exact orbit maximum is L_A = 1 − (m²+b²)/D² − m³(n²+1)(n²−m²)_+/(D²L), where x_+ = max(x,0). The"
                    + " dimension bound is attained exactly when m ≥ n. The m=1 branch recovers the b ≥ n range of Zanardi–Lewis"
                    + " Proposition 3. Their Proposition 2 covers n=1 by abelian saturation.")),
                Paragraph(Text("For m=n=2, the dimension bound is attained exactly for b ≥ 2, with L_A = 1 − (4+b²)/(4+b)². This gives 7/9"
                    + " for b=2 and 36/49 for b=3. For b=1 the exact unrestricted maximum is L_A = (59 + 6r_∗ + 3r_∗²)/80 ≈"
                    + " 0.7869340924611455 < 4/5, with r_∗ as above.")),
                Paragraph(Text("The proofs optimize Choi purities over the full unitary orbit and attain the minima by sector rotations"
                    + " and Bell-mode constructions. The general classification of saturation and the general orbit maximum"
                    + " remain open. [Library proof and equality"
                    + " conditions](../../../../../Library/HilbertOperators/zanardilewis2026observableleakage.md#exact-maxima-with-a-scalar-sector)"
                    + " · [Reviewed proofs and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7504055940)")))),
            new DocumentBlock.Section(H("Certified scalar-sector saturation in dimensions 4, 6 and 8"), Blocks(
                Paragraph(Text("For d=4,6,8, the full-orbit maximum for A=(I_d ⊗ M_d) ⊕ C on C^(d²+1) is 1−1/(d²+1), giving 16/17, 36/37 and"
                    + " 64/65. Use K=Z_d for d=4,6 and K=(Z_2)^3 for d=8, with G=K × K̂, N=d² and r=1/√(N+1). Certified phases satisfy"
                    + " λ(0)=r, |λ(g)|=1 off zero and |(Wλ)_χ|=Nr for the unnormalized character matrix W. The unitary Fourier"
                    + " normalization W/d therefore has modulus dr.")),
                Paragraph(Text("The linked rational centers use z_j=s_j(1+ix_j)/(1−ix_j), with rational x_j and signs s_j. Let f(θ) collect"
                    + " the nontrivial-row values |W(r,(z_j exp(iθ_j))_j)|²−N²/(N+1). With J′₀ the rational approximate center"
                    + " Jacobian, enclosure bounds on ‖θ‖∞≤R=10^−7 and a rational preconditioner B certify ‖I−BJ′₀‖∞<1/100,"
                    + " ‖Bf(0)‖∞<R/10 and sup ‖I−BDf(θ)‖∞<1/10. Thus θ↦θ−Bf(θ) contracts the cube into itself and has an exact zero."
                    + " Parseval supplies the omitted trivial row. The independent audit reproduced all three certificates with a"
                    + " separately computed preconditioner.")),
                Paragraph(Text("With b_g=vec(W_g)/√d, take T=Σ_g λ(g)|b_g⟩⟨b_g| and pair b_0 with the scalar sector by [[r,dr],[dr,−r]]. The"
                    + " Weyl regular representation and Bell marginals give all four unnormalized Choi targets J_11=d²r²I_(d²),"
                    + " J_12=J_21=dr²I_d and J_22=r². These attain the dimension bound. The same Fourier vectors give bordered"
                    + " group-developed complex Hadamard cores on G. Publication priority remains unestablished. Lean targets are the"
                    + " reusable contraction criterion, finite rational comparisons and Weyl-to-Choi realization. [Exact certificates,"
                    + " verifier and"
                    + " proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7507510229)")))),
            new DocumentBlock.Section(H("Scalar-sector saturation from a Paley-type partial difference set"), Blocks(
                Paragraph(Text("Let K be finite abelian of odd order d ≥ 3. If G = K × K̂ has a regular Paley-type partial difference set"
                    + " with parameters (d², (d² − 1)/2, (d² − 5)/4, (d² − 1)/4), then (I_d ⊗ M_d) ⊕ C has a quasi-orthogonal"
                    + " unitary conjugate and exact orbit maximum 1 − 1/(d² + 1). This gives 9/10 at d = 3. The sign function s has"
                    + " principal character sum zero and other character sums ±d. For r = 1/√(d² + 1), the Bell phases r + i d r"
                    + " s(g) have Fourier moduli dr with normalization 1/d. The ordinary regular representation W_g ⊗ conjugate(W_g)"
                    + " turns this into flat realignment. Pairing the zero Bell mode with the scalar sector by [[r, dr], [dr, −r]]"
                    + " realizes J_11 = d²r²I_(d²), J_12 = J_21 = dr²I_d and J_22 = r² simultaneously. [Scalar-sector proof and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7505807886)")),
                Paragraph(Text("This applies to every odd prime power d by marking half of the field lines in F_d². Trace nondegeneracy"
                    + " ensures that a nonprincipal trace-symplectic character is trivial on exactly one full line. Polhill’s"
                    + " Theorem 3.1 also gives d = 3p^(2t) for odd primes p and t ≥ 1, using K = Z_3 × (Z_p)^(2t) and its Weyl"
                    + " double (Z_3)² × (Z_p)^(4t). [Asgarli–Yip, Definition 1.1](https://arxiv.org/abs/2106.01522v2) · [Polhill,"
                    + " Theorem 3.1](https://doi.org/10.1007/s10623-009-9274-2)")),
                Paragraph(Text("The balanced-line designs and conference-Hadamard core are classical. The application is their Weyl"
                    + " realization satisfying all four Choi targets, with priority unestablished. Registered Lean targets are the"
                    + " Paley-type character-spectrum implication and the Weyl-to-Choi construction. [Library"
                    + " construction](../../../../../Library/HilbertOperators/zanardilewis2026observableleakage.md#scalar-sector-saturation-from-a-paley-type-partial-difference-set)"
                    + " · [Ikuta–Munemasa, Theorem 1(ii)(a)](https://arxiv.org/abs/2008.00609v4) · [Scalar-sector proof and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7505807886)"))))));

    private static DocumentBlock Node(
        string id, string title, Formula formula, string prose,
        string declaration, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create("aot-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Named(Formula name) => Seq(Operatorname, Grp(name));
    private static Formula Call(Formula name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula EqTo(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula IffTo(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, Parenthesized(right));
    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, Colon, Sp, domain, Comma, Sp, body);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Plus2(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula At(Formula family, Formula index) =>
        new Formula.Subscript(family, index);
    private static Formula SumOver(Formula index, Formula body) =>
        Seq(Sum, Underscore, Grp(index), Sp, body);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Fin(Formula size) => Call(F.Id("Fin"), size);
    private static Formula Family(Formula r) => Seq(Fin(r), Sp, To, Sp, Nat());
    private static Formula Index(Formula n, Formula d) => Call(F.Id("Idx"), n, d);
    private static Formula Square(Formula field, Formula n, Formula d) =>
        Seq(field, Caret, Grp(Index(n, d), Sp, F.Times, Sp, Index(n, d)));
    private static Formula Complex(Formula n, Formula d) =>
        Square(Seq(Mathbb, Grp(F.Id("C"))), n, d);
    private static Formula Adjoint(Formula value) => Seq(value, Caret, Grp(Star));
    private static Formula Trace(Formula value) => Call(F.Id("Tr"), value);
    private static Formula ReTrace(Formula left, Formula right) =>
        Call(F.Id("Re"), Trace(Seq(Adjoint(left), Sp, right)));

    // Binds r, n and d, then the given body.
    private static Formula Blocks3(Formula body)
    {
        Formula r = F.Id("r"), n = F.Id("n"), d = F.Id("d");
        return All(r, Nat(), All(n, Family(r), All(d, Family(r), body)));
    }

    private static Formula ProjFormula(Formula name, Formula trace, Formula scale, bool left)
    {
        Formula n = F.Id("n"), d = F.Id("d"), x = F.Id("X"), j = F.Id("J");
        Formula block = Call(trace, Call(F.Id("blockDiag"), x, j));
        Formula identity = Call(F.Id("I"), At(scale, j));
        Formula product = left
            ? Call(F.Id("kronecker"), identity, block)
            : Call(F.Id("kronecker"), block, identity);
        Formula blocks = Parenthesized(Seq(j, Sp, Mapsto, Sp,
            Mul(Frac(D(1), At(scale, j)), product)));
        return Disp(Blocks3(All(x, Complex(n, d),
            EqTo(Call(name, n, d, x), Call(F.Id("blockDiagonal"), blocks)))));
    }

    private static Formula KetFormula()
    {
        Formula n = F.Id("n"), d = F.Id("d"), u = F.Id("U"), k = F.Id("k"), l = F.Id("l"),
            i = F.Id("i"), j = F.Id("j");
        Formula entry = Call(F.Id("entry"), Call(F.Id("ketBra"), u, k, l), i, j);
        Formula value = Mul(Call(u, i, k), Seq(Overline, Grp(Call(u, j, l))));
        return Disp(Blocks3(All(u, Complex(n, d), All(k, Index(n, d), All(l, Index(n, d),
            All(i, Index(n, d), All(j, Index(n, d), EqTo(entry, value))))))));
    }

    private static Formula KernelFormula(Formula name, Formula row, Formula column,
        Formula left, Formula right)
    {
        Formula n = F.Id("n"), d = F.Id("d"), p = F.Id("P"), u = F.Id("U");
        Formula entry = Call(F.Id("entry"), Call(name, p, u), row, column);
        return Disp(Blocks3(All(p, Seq(Complex(n, d), Sp, To, Sp, Complex(n, d)),
            All(u, Complex(n, d), All(row, Index(n, d), All(column, Index(n, d),
                EqTo(entry, ReTrace(Call(p, left), Call(p, right)))))))));
    }

    private static Formula R0Formula()
    {
        Formula u = F.Id("U"), k = F.Id("k"), l = F.Id("l");
        Formula ket = Call(F.Id("ketBra"), u, k, l);
        return KernelFormula(F.Id("R0"), l, k, ket, ket);
    }

    private static Formula R1Formula()
    {
        Formula u = F.Id("U"), k = F.Id("k"), l = F.Id("l");
        return KernelFormula(F.Id("R1"), k, l, Call(F.Id("ketBra"), u, k, k),
            Call(F.Id("ketBra"), u, l, l));
    }

    private static Formula DiagonalPart(Formula m) =>
        Call(F.Id("diagonal"), Call(F.Id("diag"), m));

    private static Formula TermFormula()
    {
        Formula n = F.Id("n"), d = F.Id("d"), r = F.Id("R"), s = F.Id("S");
        Formula value = Sub(Trace(Seq(r, Sp, s)),
            Mul(Frac(D(1), D(2)), Trace(Seq(DiagonalPart(r), Sp, DiagonalPart(s)))));
        return Disp(Blocks3(All(r, Square(Real(), n, d), All(s, Square(Real(), n, d),
            EqTo(Call(F.Id("term"), r, s), value)))));
    }

    private static Formula Dimension(Formula n, Formula d)
    {
        Formula j = F.Id("J");
        return SumOver(j, Mul(At(n, j), At(d, j)));
    }

    private static Formula LtaFormula()
    {
        Formula n = F.Id("n"), d = F.Id("d"), u = F.Id("U");
        Formula pa = Call(F.Id("projA"), n, d), pc = Call(F.Id("projAc"), n, d);
        Formula first = Call(F.Id("term"), Call(F.Id("R0"), pa, u), Call(F.Id("R1"), pc, u));
        Formula second = Call(F.Id("term"), Call(F.Id("R0"), pc, u), Call(F.Id("R1"), pa, u));
        Formula value = Sub(D(1), Mul(Frac(D(1), Dimension(n, d)),
            Parenthesized(Plus2(first, second))));
        return Disp(Blocks3(All(u, Complex(n, d), EqTo(Call(F.Id("lta"), n, d, u), value))));
    }

    private static Formula ClaimFormula()
    {
        Formula r = F.Id("r"), n = F.Id("n"), d = F.Id("d"), j = F.Id("J"), u = F.Id("U");
        Formula positiveN = All(j, Fin(r), Less(D(0), At(n, j)));
        Formula positiveD = All(j, Fin(r), Less(D(0), At(d, j)));
        Formula unitary = Call(F.Id("unitaryGroup"), Index(n, d), Seq(Mathbb, Grp(F.Id("C"))));
        Formula values = Seq(Esc, OpenBrace, Call(F.Id("lta"), n, d, u), Sp, Mid, Sp, u, Sp,
            InMacro, Sp, unitary, Esc, CloseBrace);
        Formula bound = Sub(D(1), Frac(Sub(Plus2(SumOver(j, At(d, j)), SumOver(j, At(n, j))), r),
            Dimension(n, d)));
        Formula body = Imp(positiveN, Imp(positiveD, Call(F.Id("IsLeast"), values, bound)));
        return Disp(IffTo(F.Id("claim"),
            All(r, Nat(), All(n, Family(r), All(d, Family(r), body)))));
    }
}
