using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class PatternRealizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.";
    private static readonly LibraryNoteRef Mds = LibraryNoteRef.Create("D5/L/Algebra/lovett2018mds");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive-rank full-spark graph-pattern feasibility over an infinite field.",
        H("Full-spark matrix realization"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph-pattern"), DeclarationHandle.Create(Owner + "HasGraphPattern"),
                H("Exact graph pattern"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An off-diagonal matrix entry is nonzero exactly when its two "
                    + "indices are adjacent. The diagonal is free."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("full-spark"), DeclarationHandle.Create(Owner + "IsFullSpark"),
                H("Full spark"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every set of columns of size equal to the matrix rank is "
                    + "linearly independent over the scalar field."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exists-full-spark-iff"),
                DeclarationHandle.Create(Owner + "exists_full_spark_iff"),
                H("Feasible positive ranks"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("feasible"), F.Open, F.Id("G"), F.Comma, F.Id("K"), F.Comma, F.Id("r"), F.Close,
                    F.Sp, F.Iff, F.Sp, F.Id("degreeBound"), F.Open, F.Id("G"), F.Comma, F.Id("k"), F.Close,
                    F.Sp, F.Land, F.Sp, F.Id("blockInequalities"),
                    F.Open, F.Id("G"), F.Comma, F.Id("k"), F.Close))),
                AssessedProvenance.FromRepo(Mds),
                Blocks(
                    Paragraph(Text("Let G be a finite simple graph of order n and K an infinite "
                        + "field. For a positive integer r at most n, put k equal to n−r. An "
                        + "exact graph-pattern full-spark matrix of rank r exists exactly when "
                        + "each vertex has degree at least k and all disjoint-block inequalities hold.")),
                    Paragraph(Text("For necessity, restriction of the row space onto any at most "
                        + "r columns is surjective. An independent family of selected rows "
                        + "vanishes simultaneously off its closed neighborhood. Rank–nullity "
                        + "applied to projection onto these common zero coordinates, or to an "
                        + "r-element subset of them, gives the required neighborhood surplus. "
                        + "Every row is nonzero because full spark makes every column nonzero "
                        + "and the off-diagonal support is symmetric. Applying the same bound "
                        + "to every individual row gives the global degree condition.")),
                    Paragraph(Text("For sufficiency, the block criterion gives r admissible "
                        + "rows. In any r-column restriction, Hall's theorem matches all rows "
                        + "to permitted columns. Specializing the corresponding independent "
                        + "entry variables to a permutation matrix proves that the symbolic "
                        + "minor is nonzero. The product of all these minors and the permitted "
                        + "entry variables has a nonzero evaluation over the infinite field.")),
                    Paragraph(Text("Each other row has at most r−1 forbidden coordinates. "
                        + "For each permitted coordinate there is a row-space vector zero on "
                        + "the forbidden coordinates and equal to one at that coordinate, by "
                        + "surjectivity onto a set of r columns. Avoiding finitely many proper "
                        + "coordinate kernels makes every permitted entry nonzero at once. "
                        + "Keep the selected rows and extend by these new rows in their span."))),
                DescribeRole.Theorem))));
}
