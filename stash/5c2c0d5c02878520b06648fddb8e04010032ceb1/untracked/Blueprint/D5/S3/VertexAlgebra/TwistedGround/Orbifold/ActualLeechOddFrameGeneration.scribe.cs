using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class ActualLeechOddFrameGenerationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower-grade generation in the negative-parity Leech twisted sector.",
        H("The Odd Leech Grades and the Ising Frame"),
        Blocks(
            Paragraph(Text("The action is that of the 48 signed axes of the actual Leech frame. "
                + "The norm-four state formula has the Dong–Mason–Zhu attribution recorded by "
                + "Shimakura, arXiv:1202.6107, equation (1.3). "
                + "The grade indexed by N has unshifted tensor energy 3/2 + N/2.")),
            Entry("odd-axis-sign-square", "sign_sq", "Axis signs",
                "Both signs used to label the axes have square one."),
            Entry("odd-axis-commutation", "oddMode_commute", "Commutation across distinct axes",
                "The commuting modes of distinct signed axes restrict to commuting endomorphisms "
                + "on the negative-parity carrier."),
            Entry("odd-zero-sum", "odd_zero_sum", "Sum of the zero modes",
                "The sum of the axis zero modes is the physical tensor energy operator on the negative-parity carrier."),
            Entry("odd-grade", "oddGrade", "Physical grade",
                "The physical tensor grade is pulled back along the inclusion of the negative-parity carrier.",
                DescribeRole.Definition),
            Entry("odd-grade-membership", "mem_oddGrade", "Energy criterion for the grade",
                "Membership in grade N is equivalent to having tensor energy 3/2 + N/2."),
            Entry("odd-mode-lowering", "oddMode_lower", "Grade of a nonnegative mode image",
                "A mode of index n sends grade N into grade N − 2n when 2n is at most N."),
            Entry("odd-mode-lowering-zero", "oddMode_lower_eq_zero", "Vanishing below grade zero",
                "When 2n exceeds N the tensor basis has no vector at the resulting energy, "
                + "so the mode of index n annihilates the grade."),
            Entry("odd-descendants", "descendantGrade", "Lower-grade mode images",
                "For each signed axis and positive integer n with 2n at most N, take the image of "
                + "grade N − 2n under its Virasoro mode L(−n), and sum these subspaces.",
                DescribeRole.Definition),
            Entry("odd-highest-grade", "highestGrade", "Highest vectors",
                "Intersect the physical grade with the kernels of all strictly positive axis modes.",
                DescribeRole.Definition),
            Entry("odd-inner-core", "oddInnerCore", "Inner product on the odd carrier",
                "Restrict the positive tensor Hermitian form to the negative-parity subspace.",
                DescribeRole.Definition),
            Entry("odd-mode-adjoint", "oddMode_adjoint", "Adjoint of a signed-axis mode",
                "For the restricted tensor inner product, the adjoint of the mode of index n "
                + "is the mode of index −n."),
            Entry("odd-grade-split", "grade_split", "Grade decomposition",
                "The tensor Hermitian adjoints identify the highest subspace with the orthogonal "
                + "complement of the lower-grade images inside the grade. The two subspaces sum to "
                + "the grade and have zero intersection."),
            Entry("odd-joint-highest-grade", "jointHighestGrade", "Joint highest eigenspace",
                "Within the highest subspace, prescribe the zero-mode eigenvalue of every signed axis.",
                DescribeRole.Definition),
            Entry("odd-joint-highest-span", "highestGrade_eq_iSup_joint", "Joint eigenvector decomposition",
                "The commuting symmetric zero modes preserve the finite-dimensional highest subspace. "
                + "Their joint eigenspaces span it."),
            Entry("odd-highest-weight", "highest_weight", "Allowed weights",
                "On a nonzero highest eigenvector the Ising null relation and the Virasoro "
                + "commutator at indices 1 and −1 restrict each eigenvalue to 0, 1/2, or 1/16."),
            Entry("odd-highest-energy-bound", "jointHighestGrade_eq_bot", "Bound on primary energy",
                "The energy of a nonzero joint highest vector is the sum of its 48 weights. "
                + "Each is at most 1/2, so joint highest spaces vanish in grades N greater than 45."),
            Entry("odd-lower-grade-generation", "grade_eq_descendantGrade", "Generation above energy 24",
                "When N exceeds 45 the highest summand vanishes. The images of strictly lower "
                + "grades under negative axis modes then span the entire grade."))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
