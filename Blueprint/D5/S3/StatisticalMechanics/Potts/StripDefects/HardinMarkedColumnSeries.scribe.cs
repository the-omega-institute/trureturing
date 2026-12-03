using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Potts.StripDefects;

internal sealed class HardinMarkedColumnSeriesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single marked gap in a three-colour strip gives a determinant-squared denominator.",
        H("The marked crossed-column generating series"),
        Blocks(
            Paragraph(Text("The strip has height h = r + 2 for a natural number r, k columns and free longitudinal boundaries. "
                + "The layer notation of Salas and Sokal, Section 3.1, equations (3.1)–(3.11), "
                + "specializes to E′ empty, so H = I. The between-column bonds join equal or adjacent row indices. "
                + "At uniform coupling v = x − 1, the spin transfer entry is x to the power of the gap defect count. "
                + "The constant and linear coefficient matrices are therefore the zero- and one-defect transfers.")),
            Node("column", "Column", "Labelled columns", DescribeRole.Definition,
                "Column(r) is the type of functions from the r + 2 row indices to the three colour labels."),
            Node("collision", "collision", "Defects in one gap", DescribeRole.Definition,
                "For two labelled columns p and t of height r + 2, collision(p,t) sums the equality indicators "
                + "at equal row indices and the indicators for both orientations of every adjacent pair of row indices."),
            Node("hit", "hit", "Fixed defect transfer", DescribeRole.Definition,
                "For each r and j, hit(r,j) is the rational square matrix with entry 1 exactly when the gap "
                + "between its two column indices has j defects. Every other entry is 0."),
            Node("count", "count", "Canonical arrays of a given size", DescribeRole.Definition,
                "For each r and k, count(r,k) counts three-colour arrays with r + 2 rows and k columns "
                + "having exactly one monochromatic bond and introducing colours in row-major order, as in Hardin’s OEIS A229534."),
            Node("counts", "counts", "Canonical count series", DescribeRole.Definition,
                "For each r, coefficient n of counts(r) in the rational formal power series ring is count(r,n+1)."),
            Node("marked-series", "result", "Marked resolvent and reduced denominator", DescribeRole.Theorem,
                "For each r, set F = counts(r), C₀ = hit(r,0), C₁ = hit(r,1), A = I − XC₀ over the rationals "
                + "adjoined a polynomial variable, and S = (I − XC₀)⁻¹ over the rational formal power series ring. "
                + "Then F = X·1ᵀSC₁S1/6. There exists a rational polynomial p such that det(A) has constant coefficient 1, "
                + "det(A)²F equals p as a formal power series, and the reduced denominator of p/det(A)² divides det(A)². "
                + "The labelled transfer starts in budget one and ends in budget zero. Its block from one to zero "
                + "contains the sole marked gap, with zero-defect stretches on either side. The empty gap sequence "
                + "contributes zero. For two or more columns a monochromatic array has at least four defects, "
                + "so each one-defect array has six distinct global relabellings. The adjugate identity clears both resolvent factors."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), role);
}
