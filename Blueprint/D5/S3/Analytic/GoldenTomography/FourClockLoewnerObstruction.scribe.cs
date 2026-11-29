using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class FourClockLoewnerObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do four exterior readings force more than one active pole?",
        H("Four exterior scalar clock readings"),
        Blocks(Describe.Lean(DescribeId.Create("four-clock-loewner-det-pos"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/FourClockLoewnerObstruction.four_clock_loewner_det_pos"),
            H("A positive Loewner determinant"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Take four strictly ordered real clocks above all poles in a finite "
                    + "scalar rational response with an arbitrary constant offset and nonnegative "
                    + "residues. If two distinct poles carry positive residues, the determinant of "
                    + "the signed divided differences between the first two and last two clocks "
                    + "is strictly positive.")),
                Paragraph(Text("Dividing every residue by the product of its four clock distances "
                    + "expresses the divided-difference entries through three consecutive "
                    + "moments. The determinant factors into the two within-pair clock spacings "
                    + "and the positive second central moment multiplied by the square of the "
                    + "total rescaled weight.")),
                Paragraph(Text("The divided-difference matrix is the scalar Loewner construction "
                    + "of Mayo and Antoulas, DOI 10.1016/j.laa.2007.03.008. A one-pole response "
                    + "makes the matrix an outer product, so it cannot reproduce a four-clock "
                    + "reading with positive determinant."))),
            DescribeRole.Theorem)),
        []));
}
