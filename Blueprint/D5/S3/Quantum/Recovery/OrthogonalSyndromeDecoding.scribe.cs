using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery;

internal sealed class OrthogonalSyndromeDecodingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations.",
        H("OrthogonalSyndromeDecoding"),
        Blocks(
            Paragraph(Text(
                "For repeated independent Pauli errors with perfect syndrome extraction and "
                + "a prescribed correction each round, the conditional logical channel has "
                + "character coefficients equal to products of the per-syndrome coefficients. "
                + "Their vector is the smallest exact decoder state for reconstructing that "
                + "channel at a known round. The Czartowski and Binder Library entry gives "
                + "the proof and distinguishes this requirement from choosing a final correction.")),
            Paragraph(Text(
                "For stationary positive biases in a repetition code, the rational rank of "
                + "their log ratios controls the growth of the exact state count and its entropy. "
                + "A homogeneous three-bit code requires a single syndrome count. A calibrated "
                + "time-varying example requires all binary patterns of nonzero syndromes. "
                + "With access to the retained state, the conditional entropy of the discarded "
                + "history is the raw history entropy minus the retained state's entropy.")),
            Paragraph(Text(
                "For adaptive correction that is exact on every product input in the given "
                + "code and bath support, each recovered branch acts as logical identity "
                + "tensored with a bath operation. A correlated initialization preserves its "
                + "logical marginal on every branch precisely when all resulting bath "
                + "effects give the same conditional logical state.")),
            Paragraph(Text(
                "For a two-dimensional bath, one nonscalar history effect forces every "
                + "branch-preserved initialization to be separable. With scalar effects, "
                + "even a maximally entangled pair can satisfy branch-wise preservation. "
                + "The Acharya, Mandayam and Ng Library entry gives the proof and the "
                + "scalar-compression criterion for pure states in larger baths.")),
            Paragraph(Text(
                "A classical bath can keep one pair of local rotation rates across "
                + "every correction interval. In a three-bit repetition code, two such "
                + "baths have identical uninterrupted physical channels at all times "
                + "and final-only error one quarter. A midpoint syndrome measurement "
                + "gives logical errors eleven thirty-seconds and three thirty-seconds "
                + "under the same perfect majority recovery.")),
            Paragraph(Text(
                "Any prescribed finite order of bath moments can agree in the two "
                + "models. Two controlled probes with unequal site exposures determine "
                + "the additional expectation for the midpoint comparison. The Li "
                + "Library entry gives the exact proof and the corresponding "
                + "characteristic-function criterion for longer schedules.")),
            Describe.Lean(
                DescribeId.Create("decoding-syndrome-block"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.decoding_syndrome_block"),
                H("decoding syndrome block"),
            StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthogonal-syndrome-recovery"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.orthogonal_syndrome_recovery"),
                H("orthogonal syndrome recovery"),
            StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-transport-orthogonal"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.syndrome_transport_orthogonal"),
                H("syndrome transport orthogonal"),
            StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Dicke support constraints for exact recovery"), Blocks(
                Paragraph(Text(
                    "Let a symmetric qubit code have two logical dimensions and distance at least d. "
                    + "At each occupied Dicke weight r, form the rank-one logical matrix M_r from the "
                    + "coefficient row. Compression of the k-particle all-ones projector makes the "
                    + "weighted sum of the traceless parts of M_r vanish, with weights (r)_k for k<d. "
                    + "Vandermonde inversion forces at least d+1 occupied weights.")),
                Paragraph(Text(
                    "At exactly d+1 weights r_j, the nullspace is spanned by Lagrange weights "
                    + "λ_j=1/Π_(i≠j)(r_j−r_i). The traceless parts are λ_j times one fixed Hermitian matrix. "
                    + "Rank one and positivity force alternating logical words, with squared coefficients "
                    + "2|λ_j|/Σ_i|λ_i|. When every gap is at least d the diagonal constraints suffice "
                    + "for full error detection, and n=d² recovers the arithmetic-gap gnu code.")),
                Paragraph(Text(
                    "For a short displacement h, use h local raising operators followed by k all-ones "
                    + "projectors. The coefficient for r to r+h is β_(r,h)(r)_k/(n−h)_k, where "
                    + "β_(r,h)=binom(n−h,r)/sqrt(binom(n,r)binom(n,r+h)). For k<d−h, "
                    + "Vandermonde inversion forces every present shift to occur at least d−h+1 times. "
                    + "At minimum support the same constraint applies to each cross-logical orientation. "
                    + "With d=2t+1 and t≥2, a smallest gap t+1 would pair the support across all "
                    + "even edges. The shift amplitudes would lie on the barycentric line. Their "
                    + "squared magnitude condition requires β² divided by the product of shifted "
                    + "squared distances to be constant. This denominator decreases on stepping "
                    + "inward from either endpoint, which would force the strictly log-concave "
                    + "β² to decrease inward from both ends. Thus every gap is at least t+2.")),
                Paragraph(Text(
                    "At distance five and six occupied weights, the minimum length is 21. "
                    + "The gap bound forces n≥20. At n=20 every gap is four and the middle squared "
                    + "shift amplitude is 326700/323 times each endpoint, which exceeds four times "
                    + "their common squared magnitude and prevents cancellation. "
                    + "The Aydin–Alekseyev–Barg Example 5 attains 21. Request #1292 gives the full "
                    + "gap analysis and exact arithmetic.")),
                Paragraph(Text(
                    "At distance seven and eight occupied weights, the minimum length is 43. The "
                    + "unique support at length 43 is (0,6,12,18,25,31,37,43). For each short shift "
                    + "and orientation, multiply the moment equations by polynomials vanishing "
                    + "on subsets of shift starts and test whether the resulting amplitudes can "
                    + "sum to zero by the triangle inequality. Exact rational enumeration "
                    + "eliminates all smaller supports and certifies uniqueness at 43. Alternating "
                    + "words with barycentric magnitudes and signs (+,+,+,+,+,−,+,−) attain it. "
                    + "The paired shifts of size six cancel by reflection.")),
                Paragraph(Text(
                    "At distance nine and ten occupied weights, the minimum length is 73. The "
                    + "unique support at length 73 is (0,8,16,24,32,41,49,57,65,73). The "
                    + "same moment filter uses strict dyadic upper bounds on the radicals for "
                    + "longer sums. The Aydin–Alekseyev–Barg code with (g,m,δ,ε)=(8,4,8,−1) "
                    + "attains the support, with eight-particle marginals checked exactly.")),
                Paragraph(Text(
                    "At odd distance, each short-shift class on a minimum support with m starts has a complex "
                    + "moment nullspace represented by a barycentric vector times polynomial values "
                    + "of degree at most k=m−d+h−1. The class is feasible exactly when its prescribed "
                    + "squared moduli, after division by the squared barycentric weights, interpolate "
                    + "a real polynomial of degree at most 2k that is nonnegative on the real line. "
                    + "Factorization recovers the complex moduli, and the adjacent shift edges form "
                    + "paths, so their phases can be realized together. This gives exact semidefinite "
                    + "feasibility with rational data for each possible support.")),
                Paragraph(Text(
                    "At length 52, the distance-seven support (1,7,14,20,27,33,44,50) is "
                    + "feasible with complex but not real coefficients in the fixed Dicke basis. "
                    + "There is just one shift equation, with four amplitudes. Strict rational "
                    + "bounds on their lengths allow complex cancellation, while the difference "
                    + "of the two larger lengths is strictly between the difference and sum of "
                    + "the smaller lengths. Thus no real signs give cancellation.")),
                Paragraph(Text(
                    "The same representation excludes quadratic coefficient two in the minimum-support "
                    + "sector. Near that coefficient the shortest shift has almost t pairs and the "
                    + "associated interpolation degree is sublinear in t. Barycentric denominator "
                    + "ratios are at most exponential in t. The binomial factors make early values "
                    + "exponentially small relative to a central value, while interpolation from those "
                    + "early points has subexponential norm. The quantitative estimates give "
                    + "n>(2+1/64)t² for t≥1024. The sharp restricted coefficient and the "
                    + "unrestricted length question remain open.")),
                Paragraph(Text(
                    "For s=d+r occupied weights, the diagonal traceless data are values of a "
                    + "three-component real polynomial of degree at most r−1, divided by the "
                    + "support polynomial derivatives. A simultaneous matrix-valued interpolation "
                    + "condition for each short shift retains the shared phases. At r=2, a "
                    + "separated support with affine noncollinear Bloch data gives codes with no "
                    + "logical basis of disjoint Dicke supports.")),
                Paragraph(Text(
                    "Let F be the diagonal Bloch polynomial, L its degree, and U=F·F. If U is "
                    + "nonsquare, a shift h with m starts and p=d−h moment equations requires "
                    + "m≥max(p+1,2p+4−4L). Indeed a traceless shift polynomial Z has degree "
                    + "at most m−p−1. Its two projections on F(x) and F(x+h) have squares "
                    + "in the ratio U(x) to U(x+h) at every edge by rank-one multiplication. "
                    + "The two leading coefficients cancel in the cross-multiplied polynomial, "
                    + "giving degree at most 2(m−p−1)+4L−2. If there are more roots than "
                    + "this degree, then either U(x)/U(x+h) is a rational square or both "
                    + "projections vanish identically. A nonempty finite set of odd-multiplicity "
                    + "zeros cannot be invariant under translation. In the vanishing case "
                    + "orthogonality of the rows forces the polynomial cross product to vanish "
                    + "identically, which makes F have constant direction and U square.")),
                Paragraph(Text(
                    "There is a separate sign bound even when U is a square. Let h be "
                    + "the minimum gap, so all step-h edges are between successive "
                    + "occupied weights. The shift commutator iZ×conjugate(Z) has degree "
                    + "at most 2(m−p−1). At each edge x to y its value is a positive "
                    + "factor times n_y−n_x, by subtracting the two rank-one Gram "
                    + "products. Successive barycentric signs are opposite, making "
                    + "n_y−n_x a signed sum of two unit vectors along F. Choose a real "
                    + "linear projection e·F nonzero at all occupied nodes and let ℓ "
                    + "be its degree. At most ℓ edges have opposite projection signs "
                    + "at their ends. At the other m′ edges, the product of the "
                    + "projected commutator with e·F has the alternating barycentric "
                    + "sign of the start. Omitting gaps leaves at least 2m′−s sign "
                    + "changes. The product has degree at most 2(m−p−1)+ℓ, giving "
                    + "h≥ceil((d−r+2−3ℓ)/2).")),
                Paragraph(Text(
                    "For noncollinear affine F choose a projection perpendicular to "
                    + "the slope with a nonzero constant component. This gives ℓ=0. "
                    + "For collinear affine F, the minimum gap has a cross-color "
                    + "orientation, since at most one consecutive pair has the same "
                    + "color. Its moment equations require d−h+1 starts of a single "
                    + "orientation, and the associated pairs are disjoint. These two "
                    + "arguments give minimum spacing t+1 for d=2t+1, t≥2, with "
                    + "exactly d+2 weights. Thus n≥2t²+4t+2 in this sector. "
                    + "The unrestricted leading coefficient remains open. "
                    + "The signed polynomial argument is in request #1292.")),
                Paragraph(Text(
                    "A quadratic improvement also holds in a small growing-excess regime "
                    + "when F·F=U² for a real polynomial U. Let d=2t+1, t≥2^140 and "
                    + "1≤r≤2^−120 t. The bound is n>(2+2^−120)t², including cases "
                    + "with noncollinear Bloch directions. Choose a constant logical "
                    + "rotation so U+F₃ is nonzero at every occupied weight. Two "
                    + "polynomial spinors diagonalize the local row Gram matrices "
                    + "in that chart. Applying their off-diagonal matrix element to "
                    + "the shift equations isolates one alternating edge orientation "
                    + "without imposing any restriction on the row phases.")),
                Paragraph(Text(
                    "At the minimum gap the surviving edges of a fixed orientation "
                    + "are disjoint pairs. Removing at most deg U same-color edges "
                    + "uses a polynomial filter. The modulus of the surviving scalar "
                    + "interpolation is the Dicke factorial factor times a polynomial "
                    + "factor of degree at most 12 deg F, divided by the paired and "
                    + "unpaired barycentric denominators. Near coefficient two, the "
                    + "length budget forces both residual degrees to be small. The "
                    + "factorial factor suppresses early samples exponentially relative "
                    + "to a central sample. Lagrange interpolation from the early "
                    + "samples contradicts that nonzero central value. The constants "
                    + "are explicit in request #1292. The unrestricted coefficient "
                    + "remains open.")))))));
}
