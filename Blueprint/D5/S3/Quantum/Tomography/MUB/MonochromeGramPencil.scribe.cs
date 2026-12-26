using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Tomography.MUB;

internal sealed class MonochromeGramPencilDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Monochrome sector Gram pencil",
        H("Monochrome sector Gram pencil"), Blocks(
            Describe.Lean(DescribeId.Create("monochrome-repeated-sector-gram"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MonochromeGramPencil.repeated_sector_gram"),
                H("Connected monochrome profile line forces repeated sector Gram"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For three sectors of four real Bloch axes, use the existing physical Bloch " +
                    "Gram construction. Unit diagonals, the exact mean Gram, the stated incident " +
                    "edge-profile cyclic signed-area and zero-edge matching hypotheses imply equality " +
                    "of two distinct sector Gram matrices. The proof propagates the common line " +
                    "privately from zero-mean cyclic signed areas through nonzero edges and uses an actual kernel vector of the middle " +
                    "three-dimensional Gram with positivity of the two extreme Grams. The " +
                    "packet autocorrelation derivation of these hypotheses and the final quaternion " +
                    "orbit contradiction are separate statements; this theorem does not itself " +
                    "claim an unrestricted MUB exclusion."))),
                DescribeRole.Theorem))));
}
