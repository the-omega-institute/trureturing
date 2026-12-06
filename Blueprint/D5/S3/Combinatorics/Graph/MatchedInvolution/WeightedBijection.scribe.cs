using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class WeightedBijectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary support classes correspond bijectively to allowed connected-component multiplicities with bounded total vertex weight.",
        H("Weighted bijection"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-weightedbijection-originalcount-eq-multiplicities"),
                DeclarationHandle.Create(Prefix + "originalCount_eq_multiplicities"),
                H("Original count eq multiplicities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any admissible deficit d, the original isomorphism-class count is the cardinality of the allowed multiplicities with total d edges and vertex weight at most min(n, 2d)."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedbijection-allowedmultiplicities"),
                DeclarationHandle.Create(Prefix + "AllowedMultiplicities"),
                H("Allowed multiplicities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Multiplicity functions satisfying the parity condition, the exact edge total, and the support-order bound."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedbijection-supportmultiplicityequiv"),
                DeclarationHandle.Create(Prefix + "supportMultiplicityEquiv"),
                H("Support multiplicity equiv"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An equivalence between support classes and the corresponding allowed multiplicity functions."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedbijection-deficitmultiplicityequiv"),
                DeclarationHandle.Create(Prefix + "deficitMultiplicityEquiv"),
                H("Deficit multiplicity equiv"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An equivalence between original graph classes at an admissible deficit and allowed multiplicities at support bound min(n, 2d)."))), DescribeRole.Definition)),
        []));
}
