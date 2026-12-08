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
                Blocks(Paragraph(Text("For a composition of natural weight n, the square in column j "
                    + "at bottom height b is occupied when j is below the composition length and b is "
                    + "below the column height. RealCellLit requires an occupied square and two distinct "
                    + "points of its closed boundary whose northwest rays miss all open cell interiors. "
                    + "Section 3, p. 161, calls the square shaded when at most one boundary point is lit."))),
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
                        + "in 3 + 2 has a single grazing upper-right corner and is shaded.")),
                    Paragraph(Text("Conversely, the arithmetic test supplies a visible west edge or "
                        + "a visible exposed top edge. Its endpoints give two distinct visible boundary points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-real-cells"),
                DeclarationHandle.Create(Owner + "totalRealCells"),
                H("Total number of squares lit by real rays"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each ordered composition of natural weight n, count the "
                    + "bottom heights from zero up to the height of each column, exclusive, that "
                    + "satisfy RealCellLit. Sum these counts over all columns of all the compositions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("total-real-cells-eq"),
                DeclarationHandle.Create(Owner + "totalRealCells_eq_totalCells"),
                H("Equality of the aggregate numerators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At each weight, sum the pointwise equal counts over the "
                    + "occupied squares of every ordered composition."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-bargraph-cells-definition"),
                DeclarationHandle.Create(Owner + "totalBargraphCells"),
                H("Total number of squares in all bargraphs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each ordered composition of natural weight n, count all "
                    + "bottom heights from zero up to the height of each column, exclusive. "
                    + "Sum these counts over all columns of all the compositions."))),
                DescribeRole.Definition),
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
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("blecher-knopfmacher-mays-2025-conjecture-32"), ResolutionKind.Proved)))));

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
