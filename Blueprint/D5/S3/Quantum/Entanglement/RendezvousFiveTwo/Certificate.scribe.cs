using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo;

internal sealed class CertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer Gram checks and rational floor-sum margin for the dimension-ten witness.",
        H("Integer Gram checks and rational floor-sum margin for the dimension-ten witness."),
        Blocks(
            Node("gram", "gram", "The integer dot product of two columns of one scaled basis.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("orthogonalat", "orthogonalAt", "The integer column Gram matrix equals the square of the positive scale times the identity.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("alice-orthogonal", "alice_orthogonal", "Every Alice basis satisfies the exact integer Gram matrix identity and positive scale requirement.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("bob-orthogonal", "bob_orthogonal", "Every Bob basis satisfies the exact integer Gram matrix identity and positive scale requirement.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("intdot", "intDot", "The integer dot product of the two proposed measurement columns.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("numerator", "numerator", "The square of the integer column overlap.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("denominator", "denominator", "Ten times the squared product of the integer basis scales.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("precision", "precision", "The lower rounding denominator is 10^16.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("floorweight", "floorWeight", "The integer floor of the winning branch probability multiplied by the precision.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("rowbound", "rowBound", "Sum the floors on all five promised partners and their six winning outcome pairs.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("certificate-margin", "certificate_margin", "The sum of the 16 even-vertex rows, each with five ordered partners, of winning branch floor weights is strictly greater than 80 times 469735133247 times 10000.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
