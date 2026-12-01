using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class HaslegraveIndexCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/haslegrave2023sumindex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed root-walk coefficient vectors bound graph order in terms of the difference index.",
        H("Edge-label indices and bounded root walks"),
        Blocks(
            Describe.Lean(DescribeId.Create("edgesums"),
                DeclarationHandle.Create(Prefix + "edgeSums"),
                H("Distinct edge sums"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("S"))), Open, F.Id("G"),
                    Comma, F.Id("f"), Close, Sp, Eq, Sp, OpenBrace, F.Id("f"), Open, F.Id("u"), Close,
                    Plus, F.Id("f"), Open, F.Id("v"), Close, Sp, Bar, Sp, F.Id("uv"), Sp, InMacro, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("E"))), Open, F.Id("G"), Close, CloseBrace))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a finite simple graph G and an integer labeling f, the two orientations of "
                    + "an edge give the same sum. Haslegrave defines the edge sum in Section 1, "
                    + "printed page 1."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edgediffs"),
                DeclarationHandle.Create(Prefix + "edgeDiffs"),
                H("Distinct absolute differences"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("D"))), Open, F.Id("G"),
                    Comma, F.Id("f"), Close, Sp, Eq, Sp, OpenBrace, Bar, F.Id("f"), Open, F.Id("v"),
                    Close, Minus, F.Id("f"), Open, F.Id("u"), Close, Bar, Sp, Bar, Sp, F.Id("uv"), Sp,
                    InMacro, Sp, Sp, Seq(Operatorname, Grp(F.Id("E"))), Open, F.Id("G"), Close,
                    CloseBrace))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Haslegrave defines the absolute difference in Section 1, printed page 1. The "
                    + "Lean set uses natural absolute values, whose casts recover the nonnegative "
                    + "integer values."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sumindex"),
                DeclarationHandle.Create(Prefix + "sumIndex"),
                H("Least number of distinct sums"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"),
                    Close, Sp, Eq, Sp, Seq(Operatorname, Grp(F.Id("min"))), Sp, OpenBrace, Bar,
                    Seq(Operatorname, Grp(F.Id("S"))), Open, F.Id("G"), Comma, F.Id("f"), Close, Bar, Sp,
                    Bar, Sp, F.Id("f"), Sp, Colon, Sp, Seq(Operatorname, Grp(F.Id("V"))), Open, F.Id("G"),
                    Close, Sp, To, Sp, Sp, Seq(Mathbb, Grp(F.Id("Z"))), Comma, Sp, Seq(Operatorname,
                    Grp(F.Id("Injective"))), Open, F.Id("f"), Close, CloseBrace))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The minimum ranges over all integer injections. It is attained because an "
                    + "integer injection exists on every finite carrier."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("diffindex"),
                DeclarationHandle.Create(Prefix + "diffIndex"),
                H("Least number of distinct differences"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"),
                    Close, Sp, Eq, Sp, Seq(Operatorname, Grp(F.Id("min"))), Sp, OpenBrace, Bar,
                    Seq(Operatorname, Grp(F.Id("D"))), Open, F.Id("G"), Comma, F.Id("f"), Close, Bar, Sp,
                    Bar, Sp, F.Id("f"), Sp, Colon, Sp, Seq(Operatorname, Grp(F.Id("V"))), Open, F.Id("G"),
                    Close, Sp, To, Sp, Sp, Seq(Mathbb, Grp(F.Id("Z"))), Comma, Sp, Seq(Operatorname,
                    Grp(F.Id("Injective"))), Open, F.Id("f"), Close, CloseBrace))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The difference index uses its own minimum over the same collection of "
                    + "injections."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("degree-le-sumindex"),
                DeclarationHandle.Create(Prefix + "degree_le_sumIndex"),
                H("Every vertex degree bounds the sum index from below"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("deg"))), Open, F.Id("G"),
                    Comma, F.Id("v"), Close, Sp, Leq, Sp, Sp, Seq(Operatorname, Grp(F.Id("sum"))), Open,
                    F.Id("G"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In an injective labeling, each neighbor of v contributes a different edge sum "
                    + "at v."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("card-le-pow-diffindex-of-root-walks"),
                DeclarationHandle.Create(Prefix + "card_le_pow_diffIndex_of_root_walks"),
                H("A bound from walks of length at most R"),
                StatementSource.FromAuthor(Disp(Seq(Bar, Seq(Operatorname, Grp(F.Id("V"))), Open,
                    F.Id("G"), Close, Bar, Sp, Leq, Sp, Sp, Open, D(2), Times, Sp, F.Id("R"), Plus, D(1),
                    Close, Sp, Caret, Grp(Seq(Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"),
                    Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume every vertex has a walk from a common root of length at most R. Choose "
                    + "an injection attaining the difference index. A walk gives one signed count for "
                    + "each distinct absolute edge difference. Each count is between minus R and R. "
                    + "The counts recover the endpoint label from the root label, so they distinguish "
                    + "the vertices."))), DescribeRole.Theorem))));
}
