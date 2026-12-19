using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class DiamondCapLabelledDeficitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact labelled cap-mask deficit law for cyclic words in the original sixty-four flags.",
        H("Labelled cap fibres of the literal diamond deficit"),
        Blocks(
            Paragraph(Text(
                "The aggregate gluing formula and original local polynomials are due to Wenlin Zhang; see DiamondCapOwnedMarkGluing. Here the cap positions are fixed as a set before summing, so the result gives the exact size of each labelled fibre. Each deficit is six times the word length minus the sum of the literal owned marks.")),
            Describe.Lean(DescribeId.Create("labelled-loss-polynomial"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.labelledLossPolynomial_eq"),
                H("The polynomial of a prescribed cap set factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix any cap set S with at least two sites. Removing the centre leaves another cap in the exterior. Thus each centre sees the literal cap-containing state, and the verified inventory gives the one-site loss weights: a cap has loss five with multiplicity eighteen; a through state has losses zero, three, four, and five with respective multiplicities eight, sixteen, eight, and fourteen.")),
                    Paragraph(Text(
                        "The words with this prescribed cap set make one Cartesian product of independent finite site fibres. Multiplying the local polynomials counts the original flags with their exact multiplicities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-exact-pins-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalExactPinsCount"),
                H("The pinned exact deficit-ten fibre has an explicit size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a set R of at least two cap pins and a disjoint exact set A of additional caps. At total deficit five times the size of R plus ten, cancelling the shift due to R leaves coefficient ten of the through polynomial with the additional caps charged five each. The factor eighteen for each cap counts the choices of literal flags."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-deficit-ten-weights"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalPinnedMask_deficitTen"),
                H("The literal deficit-ten count for every additional cap mask"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With m at least two unpinned sites, factor out eighteen to the number of pins times eight to the power m minus two. The remaining weights are 196 times the number of site pairs plus 768 times the number of site triples for no additional caps, 252 times m minus one for one additional cap, 324 for two additional caps, and zero for larger masks."))),
                DescribeRole.Theorem))));
}
