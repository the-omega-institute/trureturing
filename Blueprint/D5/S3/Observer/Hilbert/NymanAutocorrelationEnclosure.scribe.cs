using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanAutocorrelationEnclosureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The autocorrelation at a reciprocal integer has a logarithmic main term and an explicit one-sided error.",
        H("Integer-dilation fractional-part autocorrelation"),
        Blocks(Describe.Lean(
            DescribeId.Create("autocorrelation-integer-enclosure"),
            DeclarationHandle.Create(
                "D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure.autocorrelation_integer_enclosure"),
            H("An enclosure at a reciprocal integer"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
            Blocks(
                Paragraph(Text("For every integer q at least one, set C(q) to half of 1 minus Euler's constant plus log(2 pi) plus log(q). " +
                    "Then q times the autocorrelation A(1/q) lies between C(q) and C(q) plus 5/(24 q).")),
                Paragraph(Text("Below q, the fractional part of t/q equals t/q except at the upper endpoint. " +
                    "The integral of the fractional part of t divided by t is q minus q log(q) plus log(q!). " +
                    "Stirling's inequalities put the error of this contribution between zero and 1/(12 q).")),
                Paragraph(Text("Above q, rescale t by q. On each unit interval the weight given by the fractional part of the rescaled variable divided by its square is increasing up to the next jump. " +
                    "The centered sawtooth has zero mean on cells of length 1/q. Its weighted integral on a cell is nonnegative and at most the increase of the weight divided by 8 q. " +
                    "Sum the weight increments before taking the infinite limit to obtain a tail error from zero to 1/(8 q). " +
                    "The mean contribution is half of 1 minus Euler's constant.")),
                Paragraph(Text("Substitution of q equal to a power of p bounds each coefficient in the symbol of the power-supported Nyman synthesis. " +
                    "Evaluation of a particular optimal constant also uses a bound on the omitted terms."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("autocorrelation-integer-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure.autocorrelation_integer_correction"),
                H("A signed cubic remainder at reciprocal integers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
                Blocks(
                Paragraph(Text("For an integer q at least one, put C(q) equal to half of 1 minus Euler's constant plus log(2 pi) plus log(q). The difference from pi squared divided by 72q to q A(1/q) minus C(q) lies between zero and 1/(24 q^3).")),
                Paragraph(Text("Integration by parts on each fine cell pairs the centered sawtooth with the weight increment and a signed integral against its third derivative. The polynomial weight vanishes at both endpoints and is bounded by 1/16. Summing the increments on each unit interval and then taking the infinite limit gives the centered tail's leading term from the inverse-square series.")),
                Paragraph(Text("The first summand of the convergent Stirling difference series gives the lower step bound. Telescoping its deficit from the upper Stirling step gives the required cubic error for the front integral."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Arith/FactorialRatio/GridAntidiagonalTrafficBound")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Constants/InnerProducts/FractionalReciprocalInnerProduct")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerPhase")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerSymbol"))
        ]));
}
