using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.AgamaCompleteSubsetCount;

internal sealed class AgamaCompleteSubsetCountFamiliesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/AgamaCompleteSubsetCount/Families.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/agama2020completesets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary pairs give a middle-binomial lower bound for complete subsets of a positive interval.",
        H("Complete subsets from complementary pairs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("agama-complete-integer-set"),
                DeclarationHandle.Create(Prefix + "Complete"),
                H("Completeness over the integers"),
                StatementSource.FromAuthor(Disp(Completeness())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Agama's Definition 3.1 (journal p. 818 and arXiv v2 p. 2) "
                    + "requires the product of the elements to be an integer multiple of their sum. "
                    + "The empty set contributes zero to the count, since zero does not divide one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("agama-complete-subset-count"),
                DeclarationHandle.Create(Prefix + "completeCount"),
                H("Counting complete subsets of the positive interval"),
                StatementSource.FromAuthor(Disp(Count())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The powerset contains every finite subset of the inclusive "
                    + "integer interval from 1 to N. Take the cardinality after filtering by completeness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("agama-complete-count-lower-bound"),
                DeclarationHandle.Create(Prefix + "choose_le_completeCount"),
                H("A middle-binomial lower bound"),
                StatementSource.FromAuthor(Disp(LowerBound())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For k at least three, use the pair {a, 4k−a} for each lower "
                        + "endpoint a from 1 to 2k−1. The pairs are disjoint, and their upper endpoints "
                        + "run from 2k+1 to 4k−1. Choose k lower endpoints, with 2 and k forced. "
                        + "The chosen pairs sum to 4k². Their forced pair products are 4(2k−1) and "
                        + "3k², so their product is divisible by 4k². Intersecting the union with the "
                        + "lower-endpoint interval recovers the chosen endpoints. Removing 2 and k "
                        + "recovers the free choice of k−2 out of 2k−3 endpoints.")),
                    Paragraph(Text("The formula uses natural-number subtraction. At k = 1 and k = 2 "
                        + "the binomial coefficient is one and the complete singleton {1} supplies "
                        + "the bound. At k = 0 the coefficient is one and the interval has no complete "
                        + "subsets."))),
                DescribeRole.Theorem))));

    private static Formula Completeness()
    {
        var a = F.Id("a");
        var set = F.Id("A");
        var elements = Seq(a, Sp, InMacro, Sp, set);
        return Seq(Forall, Sp, set, Colon, Call("Finset", Integers), Comma, Sp,
            Call("Complete", set), Sp, Iff, Sp,
            Sum, Underscore, Grp(elements), Sp, a, Sp, Mid, Sp,
            Prod, Underscore, Grp(elements), Sp, a);
    }

    private static Formula Count()
    {
        var n = F.Id("N");
        var set = F.Id("A");
        var interval = Seq(OpenBracket, D(1), Comma, Sp,
            Call("cast", n, Integers), CloseBracket, Underscore, Grp(Integers));
        return Seq(Forall, Sp, n, Colon, Naturals, Comma, Sp,
            Call("completeCount", n), Sp, Eq, Sp,
            Lvert, Sp, OpenBrace, Sp, set, Sp, Subseteq, Sp, interval, Sp, Mid, Sp,
            Call("Complete", set), Sp, CloseBrace, Sp, Rvert);
    }

    private static Formula LowerBound()
    {
        var k = F.Id("k");
        var twiceK = Seq(D(2), Sp, k);
        return Seq(Forall, Sp, k, Colon, Naturals, Comma, Sp,
            D(1), Sp, Le, Sp, k, Sp, Rightarrow, Sp,
            Call("choose", Seq(twiceK, Minus, D(3)), Seq(k, Minus, D(2))), Sp, Le, Sp,
            Call("completeCount", Seq(D(4), Sp, k, Minus, D(1))));
    }

    private static readonly Formula Integers = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
}
