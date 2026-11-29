using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class Q43MuTorsorCoordinateDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.";
    private const string Digest =
        "Kummer coordinates from the canonical map of a cyclically graded algebra.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Statement(string name, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(text))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(
        ScribeNode.Create(
            Digest,
            H("The algebraic Kummer coordinate bridge"),
            Blocks(
                Paragraph(Text(
                    "This result works with a field K, a nontrivial commutative K-algebra T, "
                    + "and an internal ZMod n-grading. The degree-zero component is assumed to consist "
                    + "of scalar elements. The canonical component at degree one multiplies the first "
                    + "factor by the degree-one projection of the second factor. A tensor whose image "
                    + "under this component is one is the algebraic sum-of-products witness.")),
                Paragraph(Text(
                    "The construction is independent of fppf cohomology. It does not convert an arbitrary "
                    + "fppf torsor or central extension into the grading hypotheses. The Kummer sequence "
                    + "provides the motivating geometric context, while the formal result begins after "
                    + "the grading and canonical-map data have been supplied.")),
                Statement(
                    "canonicalMap",
                    "The coaction canonical map",
                    "The grading coaction sends a degree-i element to that element tensored with "
                    + "the i-th basis element of the cyclic group algebra. The canonical map multiplies "
                    + "the first tensor factor with this coaction."),
                Statement(
                    "canonicalComponent",
                    "A degree component of the canonical map",
                    "For i in ZMod n, canonicalComponent i maps T tensor_K T to T by multiplying "
                    + "the first factor with the degree-i component of the second factor."),
                Statement(
                    "exists_kummer_coordinate",
                    "A cyclic graded algebra has Kummer coordinates",
                    "Assume every degree-zero element is the image of a scalar and the degree-one "
                    + "canonical map has a preimage of one tensored with the degree-one basis element. "
                    + "Then there are a unit s in K, "
                    + "a homogeneous unit u in degree one, and a K-algebra equivalence from "
                    + "AdjoinRoot (X^n - C s) to T. The equivalence sends the adjoined root to u, "
                    + "u^n is the scalar image of s, and every degree-i component is the image of "
                    + "the K-span of the i.val-th power of the adjoined root. The argument includes "
                    + "n = 1 and does not assume separability or invertibility of n."))));
}
