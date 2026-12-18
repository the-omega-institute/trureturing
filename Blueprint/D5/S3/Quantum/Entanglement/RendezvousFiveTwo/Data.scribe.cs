using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo;

internal sealed class DataDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Data.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational orthogonal basis data and the even-fiber input and output labels.",
        H("Exact rational orthogonal basis data and the even-fiber input and output labels."),
        Blocks(
            Node("dim", "Dim", "The ten-dimensional local basis index.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("slot", "Slot", "The sixteen even vertex indices.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("basisdata", "BasisData", "An integer matrix and scale representation of each of the sixteen bases.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("basisdata-scale", "scale", "The integer scale of the basis at the given even vertex.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("basisdata-entry", "entry", "The integer matrix entry at the given vertex, row and outcome column.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("alice", "alice", "Alice’s exact rational basis matrices, stored as integer matrices with scales.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("bob", "bob", "Bob’s exact rational basis matrices, stored as integer matrices with scales.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("evenvertex", "evenVertex", "The even five-bit vertex with the specified index.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("output", "output", "The two-coordinate output subset indexed in lexicographic order.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("difference", "difference", "The four-coordinate difference indexed by its omitted coordinate.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("neighbor", "neighbor", "The even vertex reached by flipping the four-coordinate difference.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("winninglabels", "winningLabels", "The six ordered pairs of disjoint two-coordinate subsets partitioning that difference.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
