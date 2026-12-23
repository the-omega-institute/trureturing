using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class LiteralDiamondEvenLaneProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact joint marked-lane product in the literal diamond chart",
        H("Exact joint marked-lane product in the literal diamond chart"), Blocks(
            Describe.Lean(DescribeId.Create("literal-even-lane-path-product"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondEvenLaneProduct.paths_eq"),
                H("All positive lane-path lengths have the same factored local inventory"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact marked joint lane histograms agree in both through parities, and their signed contrasts are reflection-invariant at fixed mark count and length sum. Thus arbitrary weights on these triples factor over a prescribed parity path and over paths between prescribed endpoints. The local data use literal flags with two reference seals. Full carrier-cycle location and asymptotic probability are not asserted by this declaration."))),
                DescribeRole.Theorem))));
}
