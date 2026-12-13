using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class GroverRandomizedBandDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/GroverRandomizedBand.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unique minimax lottery over ordinary Grover iteration counts on a symmetric angle band.",
        H("Randomized iteration counts on a symmetric Grover band"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("grover-randomized-minimax"),
                DeclarationHandle.Create(Module + "minimax"),
                H("Chebyshev coefficients give the unique optimal lottery"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Computability/boyerbrassardhoyertapp1998grover")),
                Blocks(Paragraph(Text(
                    "On the band centered at pi/4, x=cos(2 theta) ranges over [-a,a] for a=sin(2h). "
                    + "An angle-independent lottery has an odd Chebyshev polynomial whose value at one is one. "
                    + "Interpolation at the alternating nodes bounds the uniform success. The nonzero exterior "
                    + "Lagrange weights force equality at every node. A finite Taylor expansion of the dilated "
                    + "Chebyshev polynomial gives nonnegative Chebyshev coefficients, so the equality case "
                    + "is realized by a probability distribution."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("grover-randomized-zero-iterations"),
                DeclarationHandle.Create(Module + "minimax_zero"),
                H("The zero-iteration boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A single allowed count gets weight one. The first Chebyshev polynomial is the "
                    + "identity, and the guaranteed success is (1-a)/2."))),
                DescribeRole.Theorem))));
}
