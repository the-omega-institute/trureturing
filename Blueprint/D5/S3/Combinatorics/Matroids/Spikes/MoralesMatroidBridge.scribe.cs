using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesMatroidBridgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independence on each ground subset transfers the spike obstruction to any representation.",
        H("Matroid rank and ranks of column spans"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("column-representation"),
                DeclarationHandle.Create(Module + ".Represents"),
                H("Representation by all independent subsets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every subset of the matroid ground, matroid independence holds exactly when the "
                            + "corresponding indexed columns are linearly independent over the chosen field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rank-is-span-dimension"),
                DeclarationHandle.Create(Module + ".finrank_span_image"),
                H("Finite subset ranks agree with span dimensions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any finite subset of the ground of a represented matroid, the dimension of its column span "
                            + "is its extended matroid rank converted to a natural number. A matroid basis of the subset spans "
                            + "the same column space by maximality, and its cardinality computes both ranks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-column-matroid"),
                DeclarationHandle.Create(Module + ".columnMatroid"),
                H("The matroid of a finite column family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The ground is the full finite index type. The independent sets are exactly the sets of linearly "
                            + "independent columns. Dimension comparison proves the augmentation axiom."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transfer-characteristic-obstruction"),
                DeclarationHandle.Create(Module + ".ringChar_eq_two_of_endpointRanks"),
                H("The obstruction depends only on matroid data"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each leg has rank two, so its two endpoints belong to the ground. The legs cover all "
                            + "endpoints. Use the ranks of individual legs, pairs meeting either anchor, and triples containing "
                            + "both anchors. For each endpoint, use the rank of its join with the first anchor leg, or with "
                            + "the second when the endpoint belongs to the first. These ranks supply the leg-span data in "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.ringChar_eq_two_of_leg_ranks"),
                        Text(". Independence of the all-second transversal and dependence of the other four specified "
                            + "transversals then force characteristic two for every representing field."))),
                DescribeRole.Theorem))));
}
