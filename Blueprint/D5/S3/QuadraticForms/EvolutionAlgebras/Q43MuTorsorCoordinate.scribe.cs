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
                    + "and an internal ZMod n-grading A for a positive natural number n. "
                    + "The degree-zero component is assumed to consist of scalar elements. "
                    + "The canonical-map hypothesis is that some z in T tensor_K T satisfies "
                    + "canonicalMap A z = (1 : T) tensor_K AddMonoidAlgebra.single (1 : ZMod n) 1. "
                    + "Taking the degree-one coefficient gives canonicalComponent A 1 z = 1 "
                    + "in the codomain T. The same z is thus the algebraic sum-of-products witness.")),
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
                    + "the first tensor factor with this coaction.",
                    DescribeRole.Definition),
                Statement(
                    "canonicalComponent",
                    "A degree component of the canonical map",
                    "For i in ZMod n, canonicalComponent A i maps T tensor_K T to T. On a pure "
                    + "tensor, it multiplies the first factor by the degree-i projection of the second factor.",
                    DescribeRole.Definition),
                Statement(
                    "exists_kummer_coordinate",
                    "A cyclic graded algebra has Kummer coordinates",
                    "For a positive natural number n, assume every degree-zero element is the image "
                    + "of a scalar and some z in T tensor_K T satisfies "
                    + "canonicalMap A z = (1 : T) tensor_K AddMonoidAlgebra.single (1 : ZMod n) 1. "
                    + "Then there are a unit s in K, "
                    + "a homogeneous unit u in degree one, and a K-algebra equivalence from "
                    + "AdjoinRoot (X^n - C s) to T. The equivalence sends the adjoined root to u, "
                    + "u^n is the scalar image of s, and every degree-i component is the image of "
                    + "the K-span of the i.val-th power of the adjoined root. The argument includes "
                    + "n = 1 and does not assume separability or invertibility of n."))));
}
