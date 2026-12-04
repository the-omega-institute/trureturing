using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionLineTradesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal-degree trades on nine binary points.",
        H("Equal-degree trades on nine binary points"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("linetrades-is-line"), DeclarationHandle.Create(Prefix + "IsLine"),
                H("Is line"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A binary projective line is a set of three nonzero vectors closed under sums of distinct members."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("linetrades-eq-triple"), DeclarationHandle.Create(Prefix + "eq_triple"),
                H("Eq triple"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two distinct members express the line as the two vectors and their sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("linetrades-eq-of-two"), DeclarationHandle.Create(Prefix + "eq_of_two"),
                H("Eq of two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two lines containing the same two distinct points are equal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("linetrades-exists-ne"), DeclarationHandle.Create(Prefix + "exists_ne"),
                H("Exists ne"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A binary line contains a point distinct from any specified vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("linetrades-degree"), DeclarationHandle.Create(Prefix + "degree"),
                H("Degree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The degree of a point counts the lines of a finite family that contain it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("linetrades-sum-refinement"), DeclarationHandle.Create(Prefix + "sum_refinement"),
                H("Sum refinement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("On a line through distinct points x and y, the three quadratic values sum to the polar value at x and y."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("linetrades-binary"), DeclarationHandle.Create(Prefix + "Binary"),
                H("Binary"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The binary field is the integers modulo two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("linetrades-traces-eq"), DeclarationHandle.Create(Prefix + "traces_eq"),
                H("Traces eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two equal-degree line families agree if their differing lines are supported on at most nine points and the two differences are respectively isotropic and nonisotropic for an alternating form. Summing a quadratic refinement by point degrees makes the size of the nonisotropic side even. Four lines through a point would exhaust the support and force four binary quotient directions to be covered by lines among them. Each degree is therefore at most one, and a nonempty trade would give three lines on each side, contrary to parity."))),
                DescribeRole.Theorem))));
}
