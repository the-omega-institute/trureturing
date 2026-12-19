using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class IntegerTranslationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reduced rational capacities characterize interior lattice translation at integer dilates.",
        H("Integer-dilate translation of adjacent block polytopes"),
        Blocks(
            Node("translation", "Integer-dilate lattice translation", "IntegerTranslation",
                DescribeRole.Definition,
                "For each nonnegative integer n, an integral point x lies in the ambient real interior of (n+c) times the polytope exactly when x minus the integral vector z lies in the actual closed dilation by n. At n equal to zero the closed dilation is the singleton origin."),
            Node("criterion", "Reduced-capacity translation criterion", "integerTranslation_iff",
                DescribeRole.Theorem,
                "For a positive block size a and positive rational capacities on active edges, a positive integer c and an integral z give the translation precisely when z is the all-ones vector and c u(e) = 2 a v(e) + 1 at every retained edge, where u(e) and v(e) are the reduced numerator and denominator. At n=0 the translated interior lattice set is a singleton. Positivity implies that if any lattice point is interior at this scale, then the all-ones point is also interior there. Uniqueness therefore forces z to be the all-ones vector. Near a large multiple of a strict edge witness, floor every coordinate and correct one coordinate by a bounded integer. This attains the closed maximum floor(n b(e)) and the interior maximum ceil(n b(e)) minus one at all sufficiently large scales. The translated maxima differ by 2 a. Reducedness lets multiplication by u(e) attain every residue modulo v(e) at arbitrarily large scales. The residues zero and v(e) minus one force the equality. Conversely the strict integral bound with right side n u(e) + 1 is equivalent to the closed bound with right side n u(e)."),
            Node("codegree", "First interior lattice point", "codegree_eq", DescribeRole.Theorem,
                "For positive real active capacities and positive block size a, the least positive integer dilation having an interior lattice point is floor(2 a divided by the minimum active capacity) plus one. Here the theorem takes a retained edge of minimum capacity. The retained-edge minimum theorem supplies such an edge. Every positive integral point has at least 2 a at each edge and the all-ones point attains that value."),
            Node("integral", "Integral capacity words", "integralCapacity_translation_iff",
                DescribeRole.Theorem,
                "For positive integral active capacities and positive block size, a translation exists exactly when all retained capacities have one common positive integer value B dividing 2 a + 1."),
            Node("index", "Translation index equals codegree", "translation_is_codegree",
                DescribeRole.Theorem,
                "For positive rational capacities on active edges, whenever the integer-dilate translation holds, c is this least positive integer dilation. The all-ones point is its unique interior lattice point.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges")),
         DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AlternatingAdjacentSumGorenstein"))]));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-translation-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
