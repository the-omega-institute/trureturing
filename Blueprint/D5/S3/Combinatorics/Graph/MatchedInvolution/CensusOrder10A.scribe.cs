using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder10ADocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder10A.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 10, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support.",
        H("Order 10 with 0 transpositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder10a-order10k0"),
                DeclarationHandle.Create(Prefix + "order10k0"),
                H("Order 10 with 0 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 10, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder10a-order10k1"),
                DeclarationHandle.Create(Prefix + "order10k1"),
                H("Order 10 with 1 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 10, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder10a-order10k2"),
                DeclarationHandle.Create(Prefix + "order10k2"),
                H("Order 10 with 2 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 10, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder10a-order10k3"),
                DeclarationHandle.Create(Prefix + "order10k3"),
                H("Order 10 with 3 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 10, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem)),
        []));
}
