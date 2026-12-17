using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.GroverBand;

internal sealed class GroverAsymmetricCutoffDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/GroverBand/GroverAsymmetricCutoff.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp cutoff for the symmetric Grover lottery on an asymmetric interval.",
        H("The leftmost Chebyshev maximum fixes the cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("grover-asymmetric-cutoff"),
                DeclarationHandle.Create(Module + "clipping_threshold"),
                H("Clipping an angle band has an exact threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Computability/boyerbrassardhoyertapp1998grover")),
                Blocks(Paragraph(Text(
                    "For x in [-b,a], the symmetric Grover lottery remains uniquely optimal while all "
                    + "positive maxima of its odd Chebyshev polynomial are in the interval. Evaluation at "
                    + "one is a strictly positive functional of their values, by interpolation at the "
                    + "squared positive nodes. When the leftmost maximum leaves the interval, a polynomial "
                    + "direction decreases the value on every remaining maximum. A sufficiently small "
                    + "step preserves nonnegative weights and strictly improves the guaranteed success."))),
                DescribeRole.Theorem))));
}
