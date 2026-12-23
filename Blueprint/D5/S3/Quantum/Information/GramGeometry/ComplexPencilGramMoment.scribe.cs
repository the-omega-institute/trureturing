using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class ComplexPencilGramMomentDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Information/GramGeometry/ComplexPencilGramMoment.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rectangular complex matrix pencil has a Haar Gram moment given by two partial traces.",
        H("The Haar Gram moment of a rectangular pencil"),
        Blocks(Describe.Lean(
            DescribeId.Create("complex-pencil-gram-trace-sq"),
            DeclarationHandle.Create(Owner + "firstColumn_gram_trace_sq"),
            H("Mean trace of the square of the Gram matrix"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "For a positive coefficient dimension d, form a rectangular pencil P by weighting d " +
                "complex matrices by the entries of the first column of a Haar unitary. The mean trace " +
                "of the square of the right Gram matrix equals the sum of the traces of the squares of " +
                "the two marginal Gram matrices, divided by d(d+1). One pairing gives the right marginal. " +
                "Rectangular trace cyclicity turns the crossed pairing into the left marginal."))),
            DescribeRole.Theorem))));
}
