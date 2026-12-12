using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Interferometry;

internal sealed class StressLabelledRamseyDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey";
    private const string Digest = "Resolved stress labels recover Ramsey variation exactly up to the shared parity mass.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Stress-labelled Ramsey variation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stress-labelled-ramsey"),
                DeclarationHandle.Create(Gid + ".stress_labelled_ramsey"),
                H("The two parity masses determine the variation in each bin"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Give each of finitely many bins a nonnegative even and odd "
                        + "mass, with combined total one. The bare Ramsey pair uses "
                        + "their sum as weight and their difference as magnetization. "
                        + "Adding its two entries cancels the visibility and leaves "
                        + "the bin weight. The formulas for the pair are algebraic in "
                        + "the real visibility parameter. With absolute visibility at most "
                        + "one, the entries are probabilities.")),
                    Paragraph(Text(
                        "Compare two visibilities. A binary pair contributes half the "
                        + "absolute visibility difference times the absolute "
                        + "magnetization. When bin labels are discarded the magnetizations "
                        + "sum inside the absolute value. With the labels retained the "
                        + "absolute magnetizations sum, which cannot reduce variation.")),
                    Paragraph(Text(
                        "The sum of absolute magnetizations equals one minus twice "
                        + "the sum of the smaller parity mass from each bin. Replacing "
                        + "each magnetization by its total bin weight gives the "
                        + "variation of the readout that includes the pointer parity. "
                        + "At distinct visibilities the "
                        + "labelled variation reaches the corrected value exactly when "
                        + "every bin has a zero even or odd mass."))),
                DescribeRole.Theorem))));
}
