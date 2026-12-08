using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class BlecherRealRayDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/BlecherRealRay.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/blecher2025casting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The boundary rule for real northwest rays and the aggregate lit-square limit.",
        H("Northwest illumination of square cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("real-cell-lit"),
                DeclarationHandle.Create(Owner + "RealCellLit"),
                H("Square-cell illumination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Section 3, p. 161, calls an occupied square shaded when "
                    + "at most one point on its boundary is lit. RealCellLit requires two distinct "
                    + "points of the closed boundary whose northwest rays miss all open cell interiors."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("real-cell-lit-iff-cell-lit"),
                DeclarationHandle.Create(Owner + "realCellLit_iff_cellLit"),
                H("Agreement with the arithmetic cell test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A clear ray in the open west edge extends to the lower endpoint. "
                        + "A clear ray in the open exposed top edge extends to the left endpoint. "
                        + "Both statements use integral predecessor cutoffs. The square blocks "
                        + "the interiors of its east and south edges, and an occupied square above "
                        + "blocks the interior of a covered top edge.")),
                    Paragraph(Text("When the arithmetic test fails, a clear point must be the "
                        + "upper-left corner or the upper-right corner, and the two cases are "
                        + "mutually exclusive. For example, the top square of the second column "
                        + "in 3 + 2 has a single grazing upper-right corner and is shaded."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-cell-lit-iff-edge"),
                DeclarationHandle.Create(Owner + "realCellLit_iff_hasLitUnitEdge"),
                H("A fully visible unit edge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every occupied square, the two-point test is equivalent "
                    + "to a visible closed unit edge, including both endpoints. The arithmetic "
                    + "test supplies either the west edge or the exposed top edge."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-cell-lit-iff-two-corners"),
                DeclarationHandle.Create(Owner + "realCellLit_iff_two_visible_corners"),
                H("At least two visible corners"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Apply the real-ray lattice-corner criterion to each of the "
                    + "four corners. The lattice cell theorem then gives the threshold of two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-real-cells-eq"),
                DeclarationHandle.Create(Owner + "totalRealCells_eq_totalCells"),
                H("Equality of the aggregate numerators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At each weight, sum the pointwise equal counts over the "
                    + "occupied squares of every ordered composition."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-cell-series-coeff"),
                DeclarationHandle.Create(Owner + "realCellSeries_coeff"),
                H("The lit-square series at the original weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient of q to the power n counts illuminated "
                    + "squares at the original weight n, as in the definition of G₂(q) in Theorem 7, "
                    + "p. 163. The coefficient equals the corresponding lattice-model total."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-bargraph-cells"),
                DeclarationHandle.Create(Owner + "totalBargraphCells_eq"),
                H("The denominator counts composition–square pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each composition contributes its weight in squares. At "
                    + "positive weight n there are 2 raised to n − 1 compositions. The aggregate "
                    + "denominator is their product with n. At zero the empty composition "
                    + "contributes zero squares."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-real-cells-proportion-tendsto"),
                DeclarationHandle.Create(Owner + "totalRealCells_proportion_tendsto"),
                H("The northwest-lit fraction tends to three eighths"),
                StatementSource.FromAuthor(LimitFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Conjecture 32, p. 172, states that the proportion of cells lit "
                        + "by northwest light in compositions of n tends to 3/8. The numerator "
                        + "counts squares lit under the real boundary rule, and the denominator "
                        + "counts all composition–square pairs at that weight.")),
                    Paragraph(Text("At each positive weight the quotient also equals the expected "
                        + "lit fraction of a uniformly chosen composition because every composition "
                        + "has the same number of squares. The Lean sequence uses real division "
                        + "at weight zero, where there is no geometric proportion.")),
                    Paragraph(Text("The equality of the two numerators and the exact pair count "
                        + "identify the quotient with the lattice-count sequence. Its finite "
                        + "bounds squeeze the limit to 3/8 along the natural numbers."))),
                DescribeRole.Theorem))));

    private static Formula LimitFormula()
    {
        var n = F.Id("n");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var numerator = Cast(Call("totalRealCells", n), reals);
        var denominator = Cast(Call("totalBargraphCells", n), reals);
        var sequence = Seq(Open, F.Id("fun"), Sp, Cast(n, naturals), Sp, Mapsto, Sp,
            new Formula.Fraction(numerator, denominator), Close);
        return Disp(Call("Tendsto", sequence, F.Id("atTop"),
            Call("nhds", new Formula.Fraction(D(3), D(8)))));
    }

    private static Formula Cast(Formula term, Formula type) => Seq(Open, term, Colon, Sp, type, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
