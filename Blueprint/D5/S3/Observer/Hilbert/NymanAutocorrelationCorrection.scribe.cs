using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanAutocorrelationCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed remainder at a reciprocal integer is cubic in its reciprocal.",
        H("A signed remainder for the Nyman autocorrelation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("autocorrelation-integer-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanAutocorrelationCorrection.autocorrelation_integer_correction"),
                H("A signed cubic remainder at reciprocal integers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
                Blocks(
                Paragraph(Text("For an integer q at least one, put C(q) equal to half the sum of 1 minus Euler's constant, log(2 pi), and log(q). Subtract q A(1/q) minus C(q) from pi squared divided by 72q. The resulting deficit lies between zero and 1/(24 q^3), inclusive.")),
                Paragraph(Text("Integration by parts on each fine cell pairs the centered sawtooth with the weight increment and a signed integral against its third derivative. The polynomial weight vanishes at both endpoints and is bounded by 1/16. Summing the increments on each unit interval and then taking the infinite limit gives the centered tail's leading term from the inverse-square series.")),
                Paragraph(Text("The first summand of the convergent Stirling difference series gives the lower step bound. Telescoping its deficit from the upper Stirling step gives the required cubic error for the front integral."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure"))
        ]));
}
