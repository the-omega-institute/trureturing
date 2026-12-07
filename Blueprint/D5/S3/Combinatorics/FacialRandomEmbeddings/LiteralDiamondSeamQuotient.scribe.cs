using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralDiamondSeamQuotientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact physical cycle quotient for literal trureturing diamonds",
        H("Quotient the literal diamond assembly"),
        Blocks(
            Describe.Lean(DescribeId.Create("quotient-seam-classes"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondSeamQuotient.physical_cycle_via_seam"),
                H("Quotient the literal diamond assembly"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all 32 interior sign masks the source supplies the literal 20 corner-after-band arrows, a verified descending-parent certificate, and a bijection of four incident classes from incoming to outgoing port. Gluing transports the actual signed left and right seams. Every pair of raw flags, including the two unrelabelled flags of any owned mark, is in the same physical oriented cycle exactly when its compressed classes are connected. The equivalence preserves the cycle quotient. It is not the closed-form count for the iid sampler."))),
                DescribeRole.Theorem))));
}
