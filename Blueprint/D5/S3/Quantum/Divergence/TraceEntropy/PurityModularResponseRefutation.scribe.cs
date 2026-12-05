using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.TraceEntropy;

internal sealed class PurityModularResponseRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full pinching admits normalized amplitude perturbations with zero purity response and positive modular response.",
        H("A change in modular energy invisible to first-order purity"),
        Blocks(
            Node("reference", "reference", "An eight-level reference", "The reference amplitude is (1,2,4,1,1,1,1,1), with squared norm 26. All eight diagonal populations are positive.", DescribeRole.Definition),
            Node("population", "population", "Full pinching", "For a nonzero amplitude vector, full pinching retains the eight squared components divided by their sum. A common nonzero multiplier on the amplitudes leaves these populations invariant.", DescribeRole.Definition),
            Node("deficit", "deficit", "Linear entropy", "One minus the sum of squared populations is one minus the trace of the square of the fully pinched density.", DescribeRole.Definition),
            Node("modular-mean", "modularMean", "Expectation of a fixed modular operator", "Each level's energy is the negative natural logarithm of its reference probability. The expectation uses the populations of the perturbed preparation. The reference probabilities in the logarithms stay fixed.", DescribeRole.Definition),
            Node("claim", "claim", "Proportional first variations", "At this reference, one real coefficient would need to convert the first variation of the purity deficit into the first variation of the modular expectation for every real amplitude velocity.", DescribeRole.Definition),
            Node("result", "result", "An independent modular response", "Vary the first three amplitudes with velocities 2, −5/4 and 1/8; keep the other five fixed. The squared norm has zero derivative. The first three population derivatives are then 4/26, −5/26 and 1/26. Their total and their inner product with the reference population vanish. The resulting derivative of the purity deficit is zero, while the derivative of the fixed modular expectation is 3 log(4)/26, strictly positive. At rational parameter values these amplitudes represent integer rays after clearing denominators.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
