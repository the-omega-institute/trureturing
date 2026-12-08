using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class WeightedCycleGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.";
    private static readonly LibraryNoteRef CycleSource =
        LibraryNoteRef.Create("D5/L/HilbertOperators/chien2013projective");
    private static readonly LibraryNoteRef GainCycleSpectrum =
        LibraryNoteRef.Create("D5/L/HilbertOperators/reff2012spectral");
    private static readonly LibraryNoteRef TridiagonalInverse =
        LibraryNoteRef.Create("D5/L/HilbertOperators/usmani1994inversion");
    private static readonly LibraryNoteRef WeightedGainSachs =
        LibraryNoteRef.Create("D5/L/HilbertOperators/samanta2021gain");
    private static readonly LibraryNoteRef FivePeriodJacobi =
        LibraryNoteRef.Create("D5/L/HilbertOperators/arroyo2023number");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive adjacent weights and a unit closing phase determine feasibility and complex rank on a chordless cycle with prescribed zero nonedges.",
        H("Feasibility and rank of weighted chordless Gram cycles"),
        Blocks(
            Node("cycleGram", "The fixed-zero cycle",
                "Use n = m + 4 labels. In block order, the m + 2 consecutive interior vertices come first and the two endpoints come last. The diagonal is one. Successive interior edges have real weights b, the two path attachments have weights a and c, and the oriented edge from the last endpoint back to the first has entry dz. The reverse entry is d conjugate(z). Every nonedge entry is zero. At common positive modulus r, the unit-gain cycle spectrum gives the Gram spectrum by scaling by r and adding one to each eigenvalue.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(GainCycleSpectrum)),
            Node("interior_posDef", "Positive definiteness of the interior",
                "Suppose the full matrix is positive semidefinite, the first attachment weight is nonzero, and every interior edge weight is nonzero. An interior kernel vector extended by zero at the endpoints has full quadratic form zero, hence is in the full kernel. The first endpoint equation and the successive interior row equations force every coordinate to vanish."),
            Node("posSemidef_iff_residual", "Schur reduction",
                "Under the same nonzero weight hypotheses, the full matrix is positive semidefinite exactly when the interior B is positive definite and the two-endpoint Schur complement is positive semidefinite. For invertible B and attachment columns E, the residual is A − E* B⁻¹ E, with A the endpoint block."),
            Node("rank_eq_add_residual", "Rank under elimination",
                "If B is positive definite, the two invertible block triangular factors reduce the rank to n − 2 plus the rank of the residual."),
            Node("inverse_entries", "The three inverse entries",
                "Let D be the determinant of the interior, L its leading minor of order n − 3, R its trailing minor of the same order, and C its edge product. When D ≠ 0, the ordinary inverse has first and last diagonal entries R/D and L/D and upper corner σC/D with σ = (−1)^(n−1). The corner cofactor minor is lower triangular with the interior weights on its diagonal. The endpoint specialization of the inverse theorem on p. 413 assumes D ≠ 0. The Lean identity also covers D = 0, when the totalized matrix inverse is zero and each quotient by D evaluates to zero.",
                provenance: AssessedProvenance.FromRepo(TridiagonalInverse)),
            Node("feasible_iff", "Feasibility at a unit phase",
                "For positive interior weights, positive a and a unit phase z, feasibility requires B positive definite, s and t nonnegative, and st at least d² + ρ² − 2σdρ Re(z). These conditions suffice. Here s = 1 − a²R/D, t = 1 − c²L/D, and ρ = acC/D. The quantity on the right is the squared modulus of d conjugate(z) − σρ. For positive weights, Section 4, Theorem 4.1 gives an independent spectral identity. The unique cycle contributes −2aCcd Re(z) to the constant coefficient of the characteristic polynomial of the weighted gain adjacency. The Gram characteristic polynomial is obtained by translating the argument by one.",
                provenance: AssessedProvenance.FromRepo(WeightedGainSachs)),
            Node("rank_cases", "Exact rank on the feasible set",
                "The rank is n for strict inequality. At equality it is n − 1 if s or t is positive. It is n − 2 exactly when both residual diagonals vanish. These cases exhaust the feasible set."),
            Node("realization_iff", "Least complex realization dimension",
                "A family of unit vectors in complex dimension k has the prescribed Gram matrix exactly when that matrix is positive semidefinite and has rank at most k. A Gram factor has the same rank as its Gram matrix. Choosing an orthonormal basis of the span of its columns attains the lower bound, and adding zero coordinates gives the larger dimensions."),
            Node("phase_at_zero_diagonal", "A vanishing residual diagonal",
                "For positive weights and a feasible unit phase, either zero residual diagonal forces the closing modulus to equal ρ and the phase to equal σ. The determinant inequality forces the off-diagonal to vanish."),
            Node("corank_two_iff", "All corank-two cycles",
                "For positive weights and a unit phase, the matrix is positive semidefinite of rank n − 2 exactly when B is positive definite, a = √(D/R), c = √(D/L), d = C/√(LR), and z = σ. The diagonal equations determine the positive square roots and the off-diagonal equation determines the closing modulus and phase."),
            Node("complete_corank_two", "Completion of a positive definite interior",
                "Every positive definite unit-diagonal interior with positive adjacent weights gives positive completed weights. At these weights the only feasible phase is σ and its rank is n − 2."),
            Node("unequal_five_state", "Five distinct moduli",
                "Take the two interior weights to be 1/3 and 1/2. Then D = 23/36, L = 8/9, and R = 3/4. The squared moduli around the cycle are 23/27, 1/9, 1/4, 23/32, and 1/24. The corresponding Gram matrix is realized by unit vectors exactly at phase +1 in dimensions at least three. Theorem 1.9(b), equation (1.11), gives these positive edge weights in the purely off-diagonal five-period Jacobi family with two closed gaps. Setting α = 1/3 and β = 1/2 gives the same tuple starting at the first interior edge. The Gram phase and dimension follow from the Schur criterion.",
                provenance: AssessedProvenance.FromRepo(FivePeriodJacobi)),
            Node("normalized_product", "The oriented product in path gauge",
                "Multiplying the oriented entries around the cycle gives aCcd times z. The modulus of the product is aCcd for positive weights and a unit phase. Division by that modulus recovers z. Example 2.5 exhibits the cycle product in an equal-modulus realization.",
                provenance: AssessedProvenance.FromRepo(CycleSource)),
            Node("gauge_raw", "Diagonal unitary normalization",
                "Start with arbitrary nonzero complex entries on the oriented edges, their conjugates on reverse edges, ones on the diagonal, and zeros on every nonedge. Diagonal phases given by conjugates of successive normalized prefix products make all path entries positive. The closing phase is the original oriented product divided by its modulus. Theorem 3.2 uses the corresponding spanning-tree recovery of edge phases.",
                provenance: AssessedProvenance.FromRepo(CycleSource)),
            Node("raw_cycle_invariants", "Positivity and rank in any gauge",
                "The diagonal unitary congruence preserves positive semidefiniteness and rank, so the path-gauge criterion applies to the original labelled cycle."),
            Node("phase_exists_and_tight", "Existence and a singleton phase",
                "Assume every interior edge weight b(i) is positive, a > 0, c > 0, and d > 0. There exists a feasible unit phase exactly when B is positive definite, both residual diagonals are nonnegative, and st is at least (d − ρ)². With these positive weights, a positive definite B and nonnegative residual diagonals, equality gives exactly the phase σ, including when both diagonals are positive."))));

    private static DocumentBlock Node(string name, string title, string prose,
        DescribeRole role = DescribeRole.Theorem, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("weighted-cycle-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
