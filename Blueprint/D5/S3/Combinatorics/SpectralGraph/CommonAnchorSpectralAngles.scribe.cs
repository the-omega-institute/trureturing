using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CommonAnchorSpectralAnglesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles.";

    private static readonly LibraryNoteRef MichelODonnchaBasu =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/michelodonnchabasu2026spectralangles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact spectral angles and the effect of requiring every common-anchor weight to be nonzero.",
        H("Common-anchor spectral angles"),
        Blocks(
            Node("allowed-arc", "The spanning cycle and its additional returns", "AllowedArc",
                DescribeRole.Definition,
                "On vertices 0 through n there are shifts j → j + 1 for j < n, the spanning "
                + "return n → 0, and an additional return j → 0 for each j in the chord set T. "
                + "The additional return from 0 is a loop of length one. The theorem assumes "
                + "n is absent from T so that the spanning return occurs only once."),
            Node("exact-support", "Exact real matrix support", "ExactSupport", DescribeRole.Definition,
                "The directed arc from source j to destination i carries entry A[i,j]. "
                + "This entry is nonzero exactly when the arc is allowed. Every off-anchor "
                + "diagonal entry vanishes, and A[0,0] is nonzero if and only if n = 0 or 0 ∈ T. "
                + "When n = 0, the spanning return is itself a loop, so the one-by-one matrix "
                + "A = [1] has exact support with T empty."),
            Node("weighted-matrix", "The native weighted matrix", "anchorMatrix", DescribeRole.Definition,
                "Over a type with zero, entry (0,j) is v_j, entry (j + 1,j) is w_j for j < n, "
                + "and every other entry is zero. The index n of the shift weights is unused."),
            Node("determinant", "The common-anchor determinant", "det_anchor", DescribeRole.Theorem,
                "Over any commutative ring, det(zI − A) is z^(n + 1) minus the sum over "
                + "0 ≤ j ≤ n of v_j times the product of the w_k for k < j times z^(n − j). "
                + "The empty product at the loop is one, and the spanning return gives "
                + "the constant term. Transpose the matrix and expand along its first row. "
                + "One minor is triangular and the other has the same sparsity pattern, "
                + "which gives the formula by induction."),
            Node("exact-angle", "The exact-support angle criterion", "exact_spectral_angle",
                DescribeRole.Theorem,
                "Fix any chord set T omitting the spanning return, any real angle θ and any "
                + "nonzero real r. Write N = n + 1 and q_j = n − j for j in T. Put "
                + "s_j = sin(q_j θ), c_j = cos(q_j θ), S = sin(Nθ) and C = cos(Nθ). "
                + "There exists a real matrix of exact support with eigenvalue r exp(iθ) "
                + "if and only if either every s_j vanishes and S = 0, or some s_j is nonzero "
                + "and both of the following obstructions are absent. The first is S = 0 "
                + "with exactly one nonzero s_j. The second is a real κ with c_j = κ s_j "
                + "for every chord and C = κ S. This covers every nonempty allowed chord "
                + "set and every θ in (0,π), the paper’s spectral-angle range for r > 0.",
                "Setting every shift weight to one realises any prescribed nonzero "
                + "coefficients a_j and b in z^N + Σ_j a_j z^q_j + b via the negatives "
                + "of those coefficients on the returns. At unit radius, the imaginary "
                + "equation is Σ_j s_j a_j = −S, and the real equation sets "
                + "b = −C − Σ_j c_j a_j. When some s_j is nonzero, the two obstructions "
                + "are precisely the cases where a zero coordinate or a zero constant "
                + "term is forced everywhere on the affine solution space. A finite union "
                + "of proper affine hyperplanes leaves a point. When every s_j vanishes, "
                + "S must vanish. Then C is nonzero and one of the all-one and all-two "
                + "coefficient vectors gives b nonzero. For a single chord with s ≠ 0 the "
                + "criterion reduces to S ≠ 0 and Cs ≠ cS. Real scaling preserves support "
                + "and supplies the specified radius.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("michel-odonncha-basu-2026-common-anchor-exact-support"),
                    ResolutionKind.Proved)),
            Node("six-vertex-contrast", "A six-cycle separating the two support conditions",
                "six_cycle_support_contrast", DescribeRole.Theorem,
                "In one-based indexing, add the returns 4 → 1 and 5 → 1 to the six-cycle. "
                + "Give the cycle edges weight one and the two chords weights two and zero, "
                + "respectively. This permissive matrix has eigenvalue i. For every exact "
                + "real weighting, the spectrum omits ir for every nonzero real r. The "
                + "chord deficits are 2 and 1, their gcd divides 6, and 4 is the least "
                + "positive integer failing to divide 6. The count 2 exceeds ⌊5/4⌋, "
                + "so both permissive conditions hold while exact support excludes π/2.",
                "Write the cycle weights in order as w₁ through w₆, and the chord weights "
                + "as w₇ and w₈. The determinant is z^6 − w₁w₂w₃w₇ z^2 "
                + "− w₁w₂w₃w₄w₈ z − w₁w₂w₃w₄w₅w₆. At ir the imaginary part is "
                + "−w₁w₂w₃w₄w₈r, which is nonzero under exact support. For the permissive "
                + "assignment the determinant reduces to z^6 − 2z^2 − 1 and vanishes at i."))));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string statement, string? proof = null,
        OpenProblemResolutionClaim? resolutionClaim = null) =>
        Describe.Lean(DescribeId.Create("common-anchor-" + id), DeclarationHandle.Create(Module + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(MichelODonnchaBasu),
            proof is null ? Blocks(Paragraph(Text(statement))) :
                Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role,
            openProblemResolutionClaim: resolutionClaim);
}
