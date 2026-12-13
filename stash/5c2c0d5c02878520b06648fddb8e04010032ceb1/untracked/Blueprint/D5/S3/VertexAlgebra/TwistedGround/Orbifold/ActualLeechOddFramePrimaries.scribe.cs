using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class ActualLeechOddFramePrimariesDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite basis of joint Ising primaries generates the actual odd Leech sector under negative modes.",
        H("Finite Joint Ising Primaries of the Odd Leech Sector"),
        Blocks(
            Entry("odd-finite-grade-sum", "exists_oddGrade_sum", "Finite grade decomposition",
                "Group the finitely supported tensor basis coordinates by physical grade and apply "
                + "the negative-parity projection, which preserves each grade."),
            Entry("odd-negative-axis-word", "negativeAxisWord", "Words of negative modes",
                "Compose the indicated strictly negative Virasoro modes of the signed axes. "
                + "The empty word acts by the identity.",
                DescribeRole.Definition),
            Entry("odd-negative-axis-span", "negativeAxisWordSpan", "Span of descendants",
                "Take the complex span of the images of the given vectors under all such words.",
                DescribeRole.Definition),
            Entry("odd-finite-joint-primaries", "exists_finite_joint_primaries", "Finite primary basis",
                "Choose a finite linearly independent set spanning the sum of the highest subspaces "
                + "in grades 0 through 45, with physical energy at most 24. Each vector lies in one "
                + "physical grade, is killed by all positive axis modes, and has simultaneous "
                + "zero-mode eigenvalues in {0, 1/2, 1/16}. Induction on the grade shows that "
                + "negative-mode words on these vectors span the whole negative-parity carrier."))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
