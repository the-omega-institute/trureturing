using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpecialPartition;

internal sealed class CliquePaddingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Padding a graph so triangle factors become clique factors",
        H("Clique padding"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("padded-vertex"),
                DeclarationHandle.Create(Prefix + "PaddedVertex"),
                H("Padded vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Padded vertices contain the old vertex set and indexed fresh row vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("clique-padding"),
                DeclarationHandle.Create(Prefix + "cliquePadding"),
                H("Clique-padding graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Old adjacency is preserved and every old vertex is adjacent to every fresh vertex. "
                        + "Two fresh vertices are adjacent exactly when their row indices differ."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("has-clique-factor"),
                DeclarationHandle.Create(Prefix + "HasCliqueFactor"),
                H("Clique factors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "HasCliqueFactor records a partition into cliques of the target order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("card-padded-vertex"),
                DeclarationHandle.Create(Prefix + "card_paddedVertex"),
                H("Padding cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and 3m old vertices, the (k − 3)m fresh vertices give total order km."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("clique-padding-iff-triangle-factor"),
                DeclarationHandle.Create(Prefix + "cliquePadding_iff_triangleFactor"),
                H("Padding reduction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and 3m old vertices, a triangle factor extends by giving each triangle "
                        + "one vertex from each fresh row. Conversely, a k-clique factor has m blocks. Each "
                        + "block takes at most one vertex per row, so coverage forces exactly one from every "
                        + "row and leaves a triangle of old vertices in each block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("connected-padding"),
                DeclarationHandle.Create(Prefix + "connectedPadding"),
                H("Connected padding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "connectedPadding attaches a fresh clique to every old vertex through its "
                        + "distinguished fresh vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("card-connected-padding-vertex"),
                DeclarationHandle.Create(Prefix + "card_connectedPaddingVertex"),
                H("Connected-padding cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The connected padding adds exactly k fresh vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("connected-padding-connected"),
                DeclarationHandle.Create(Prefix + "connectedPadding_connected"),
                H("Connectedness after padding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A positive fresh clique keeps the padded graph connected."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("connected-padding-iff-clique-factor"),
                DeclarationHandle.Create(Prefix + "connectedPadding_iff_cliqueFactor"),
                H("Connected reduction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 2, any fresh vertex other than zero can share a k-clique only with other "
                        + "fresh vertices. Its block must therefore be the whole fresh clique. Removing that "
                        + "block recovers an old clique factor, and adding it gives the converse."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("has-clique-factor-iff-good-equal-old"),
                DeclarationHandle.Create(Prefix + "hasCliqueFactor_iff_goodEqual_old"),
                H("Old-block transport"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If two embedded old vertices have extended distance at most d exactly when the "
                        + "originals are equal or adjacent, transporting blocks along the embedding gives an "
                        + "equivalence between k-clique factors and GoodEqual partitions of its image."))),
                DescribeRole.Theorem))));
}
