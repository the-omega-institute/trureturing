using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class DirectedFlagColorContractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two directed seam channels contract local color assignments without losing orientation.",
        H("Directed flag color contraction"),
        Blocks(
            Describe.Lean(DescribeId.Create("directed-seam-coloring"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DirectedFlagColorContraction.oriented_partition"),
                H("Contract the directed color channels"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each incoming exposed flag and its return corner contributes a separate directed channel. The global coloring is invariant under the corner-after-band permutation, not under the individual involutions. Arbitrary local predicates allow color pins on actual flags."))),
                DescribeRole.Theorem))));
}
