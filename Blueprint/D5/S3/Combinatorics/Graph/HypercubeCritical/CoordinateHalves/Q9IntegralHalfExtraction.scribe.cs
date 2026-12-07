using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves;

internal sealed class Q9IntegralHalfExtractionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9IntegralHalfExtraction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integral extraction of Huang half components",
        H("Integral extraction of Huang half components"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-half-extraction"),
                DeclarationHandle.Create(Module + ".integral_half_extraction"),
                H("A separated integral piece has a ternary opposite lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a and b be separated pieces in the first half of a " +
                        "Huang word. If a is integral, its opposite lift u = (3I − T)a is " +
                        "integral as well. Transverse orthogonality makes the sum of " +
                        "u(x)(u(x) − w(x)) zero, where w is the ternary opposite half " +
                        "of the whole word.")),
                    Paragraph(Text("Each summand is nonnegative because a nonzero integer " +
                        "has magnitude at least one. At every site where u is nonzero, " +
                        "equality gives u(x) = w(x) and the complementary lift vanishes.")),
                    Paragraph(Text("For a balanced cubic support in Q9, the extracted " +
                        "word saturates all three neighbors of each of its nonzero sites. " +
                        "A connected support therefore stays connected in each coordinate " +
                        "half. This removes disconnected compressions from the 39-point " +
                        "half search in Hong–Wu–Xia Problem 2."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9HalfExtraction"))
        ]));
}
