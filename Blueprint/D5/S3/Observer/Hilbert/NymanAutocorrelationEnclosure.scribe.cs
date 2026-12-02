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
