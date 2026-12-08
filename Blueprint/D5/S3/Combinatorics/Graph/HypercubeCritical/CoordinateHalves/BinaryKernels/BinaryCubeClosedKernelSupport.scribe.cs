using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryKernels;

internal sealed class BinaryCubeClosedKernelSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryKernels/BinaryCubeClosedKernelSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum binary closed kernel words in odd cubes",
        H("The parity lift and closed neighborhoods"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("minimum-closed-kernel-support"),
                DeclarationHandle.Create(Module + ".minimum_closed_kernel_support"),
                H("Minimum supports in odd dimensions are closed neighborhoods"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In odd dimension n at least five, a nonzero binary word fixed by adjacency " +
                        "with support of size at most n + 1 has support exactly the closed neighborhood of a vertex.")),
                    Paragraph(Text("Append each vertex's parity bit and extend the word by zero on the other " +
                        "parity shore. The lift preserves the weight and lies in the even-dimensional adjacency " +
                        "kernel. Dropping the new bit from its minimum neighbor shell adds the center to the " +
                        "original coordinate neighbors.")),
                    Paragraph(Text("In the separated 126 + 132 branch of Hong, Wu and Xia's Problem 2, " +
                        "this identifies the eight odd Q2 fiber indices with one closed Q7 neighborhood " +
                        "whenever the projected binary word attains minimum weight."))),
                DescribeRole.Theorem)),
        []));
}
