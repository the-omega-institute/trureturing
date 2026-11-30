using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9ThirteenPureComplementDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centre stabilizer excludes a complementary star from an eight-bank pure line.",
        H("Small pure circuits and their complements"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-pure-star-orbit"),
                DeclarationHandle.Create(Directory + "Q9PureStarExclusion.no_chosen_star"),
                H("A connected balanced cubic component cannot have a transverse star as its chosen support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The signed transverse equation makes every leaf field a nonzero scalar multiple of the same free profile. Permuting the four transverse coordinates about the centre therefore preserves chosen membership. The unsigned adjacency equation modulo two recovers the other parity from the chosen side and extends the symmetry to the full component.")),
                    Paragraph(Text("The centre stabilizer acts transitively on the four transverse directions. At a centre vertex either all four corresponding neighbours belong to the component or none does. Cubic regularity leaves zero transverse edges from the centre, contradicting connectivity between the centre and the occupied leaves."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-thirteen-small-pure-line"),
                DeclarationHandle.Create(Directory + "Q9ThirteenPureComplement.small_pure_line_of_thirteen_pure"),
                H("A thirteen-pure candidate has a pure circuit of size at most eight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose a minimal nonzero transverse codeword in the pure part of one colour. A linear combination cancelling one coordinate would have smaller support, so the shortening to its support is one-dimensional. The opposite colour gives a nonzero vector on the complement. Self-duality of the eight-dimensional transverse code bounds the circuit size by eight.")),
                    Paragraph(Text("At size eight the complementary shortening is one-dimensional. A transverse star in that complement supplies a nonzero codeword and would force the opposite colour to use exactly that star. The four-leaf orbit obstruction excludes this case from the 129-point chosen side of the five-free-axis branch of Hong, Wu and Xia's Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}
