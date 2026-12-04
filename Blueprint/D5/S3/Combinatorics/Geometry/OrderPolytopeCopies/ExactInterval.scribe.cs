using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class ExactIntervalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");
    private static readonly LibraryNoteRef PosetPolytopes =
        LibraryNoteRef.Create("D5/L/Convexity/stanley1986posetpolytopes");
    private static readonly LibraryNoteRef BinaryPatterns =
        LibraryNoteRef.Create("D5/L/Combinatorics/codex2026first");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact copy counts for three disjoint two-element chains.",
        H("Exact copy counts for three disjoint two-element chains"),
        Blocks(
            Describe.Lean(DescribeId.Create("orderpolytope-extremepoints"),
                DeclarationHandle.Create(Module + ".orderPolytope_extremePoints"),
                H("Extreme points of the real order polytope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(PosetPolytopes),
                Blocks(Paragraph(Text("Stanley’s Corollary 1.3 characterizes order-polytope vertices as characteristic functions of filters. Here a filter chooses one of three binary pairs independently in each chain. The chain pair coordinates are (0, 3), (1, 4) and (2, 5). Each component has real coordinates satisfying zero at most the lower coordinate, which is at most the upper coordinate, which is at most one. The three binary vertices are extreme. Every point of the triangle is their convex combination with weights one minus the upper coordinate, the upper minus the lower coordinate, and the lower coordinate. Taking products yields the 27 extreme points of the order polytope."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mem-fittingcopies-iff-extremepoints-image"),
                DeclarationHandle.Create(Module + ".mem_fittingCopies_iff_extremePoints_image"),
                H("Which copies are counted"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A positive scale and a real translation fit exactly when the image of the order polytope's extreme-point set lies in the host. Distinct parameter pairs give distinct geometric vertex sets."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-registered-interval"),
                DeclarationHandle.Create(Module + ".exact_registered_interval"),
                H("Exact maxima for host sizes 27 through 90"),
                StatementSource.FromAuthor(Disp(IntervalStatement())),
                AssessedProvenance.FromRepo(Source, BinaryPatterns),
                Blocks(Paragraph(Text("For every integer N from 27 through 90, every N-point subset of real six-space contains at most the indicated number of positive scaled translates of the extreme-point set. A host of size N attains the bound. The counts are one for 27–44, two for 45–53, three for 54–71, four for 72–80, five for 81–89, and six at 90. The companion binary-pattern note supplies the general three-copy lower bound, giving 54 for this 27-vertex template. Its general two-copy bound gives 41 here. The product estimate and the scale split give the two-, four-, five- and six-copy lower thresholds. The explicit unit-scale witnesses attain those thresholds and the three-copy threshold. Adding points extends the witnesses to size N. The next threshold excludes an additional copy, with seven copies requiring at least 99 points. Mou's effectiveness question for this poset at unrestricted sizes remains open."))),
                DescribeRole.Theorem))));

    private static Formula IntervalStatement()
    {
        var n = F.Id("N");
        var intervalCount = new Formula.FunctionCall(FormulaIdentifier.Create("intervalCount"), [n]);
        var extremal = new Formula.FunctionCall(FormulaIdentifier.Create("IsExtremal"), [n, intervalCount]);
        return Seq(Forall, Sp, n, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            D(2, 7), Sp, Le, Sp, n, Sp, Le, Sp, D(9, 0), Sp, Rightarrow, Sp, extremal);
    }
}
