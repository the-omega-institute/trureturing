using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class DoubleStarArithmeticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/fokamsouopbitjoka2026doublestar");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two attained arithmetic bounds for a double star coincide for all positive leaf counts.",
        H("Exact arithmetic bounds for double stars"),
        Blocks(
            Definition("double-star-lower-term", "lowerTerm", "Rounded lower term", LowerTerm(),
                "For a positive denominator, ceilDiv is the ceiling of the rational quotient. "
                + "Lean's natural-number ceiling division assigns zero at denominator zero. "
                + "All subtraction in these formulas is natural-number subtraction."),
            Definition("double-star-upper-term", "upperTerm", "Upper term for one enlargement", UpperTerm(),
                "The two branches use the greatest common divisor and the larger leaf count, respectively."),
            Definition("double-star-lower-minimum", "lowerMin", "Minimum over denominators", LowerMinimum(),
                "The infimum is taken in the natural numbers. For positive leaf counts the index set contains one and is finite, "
                + "so this is the attained minimum in Theorem 6.4."),
            Definition("double-star-upper-minimum", "upperMin", "Minimum over enlargements", UpperMinimum(),
                "The coordinatewise enlargement set includes the original pair. Its values are natural numbers, "
                + "so it has a least attained value even though the index set is unbounded."),
            Describe.Lean(DescribeId.Create("double-star-arithmetic-equality"),
                DeclarationHandle.Create(Prefix + "result"), H("Equality of the attained minima"),
                StatementSource.FromAuthor(Disp(Result())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Each positivity assumption is necessary. For leaf counts (0, 2) or (2, 0), "
                        + "the only allowed denominator is one, giving lower minimum 5. The upper minimum is 4, "
                        + "attained at the same pair. Every enlargement has gcd at most its coordinate sum, "
                        + "and its larger coordinate is at least two, so its construction value is at least 4.")),
                    Paragraph(Text("At denominator one the lower term is three times the total leaf count minus one. "
                        + "At any denominator at least the total leaf count, all three ceilings are one and the term is three times the denominator. "
                        + "Thus the lower minimum bounds the term at every positive denominator.")),
                    Paragraph(Text("For each enlargement, use its greatest common divisor as denominator to bound the lower minimum "
                        + "by the first upper term. Use the maximum as denominator for the second upper term. "
                        + "At that denominator the individual ceilings are one and the ceiling of the sum is at most two.")),
                    Paragraph(Text("At a minimizing denominator, the ceiling of the sum equals either the sum of the individual ceilings "
                        + "or one less. The latter would make the lower term at least three times the total leaf count, "
                        + "contradicting the trial at denominator one. Round the two counts up to multiples of the minimizing denominator. "
                        + "Their greatest common divisor is at least that denominator, which bounds the upper minimum by the lower minimum.")),
                    Paragraph(Text("Theorems 6.1 and 6.4 of the paper, together with induced-subgraph monotonicity as used in Theorem 6.8, "
                        + "place the minimum abelian Cayley host order between these two values. Through those published graph bounds, "
                        + "the arithmetic identity gives the exact host order."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fokam-souop-bitjoka-2026-double-star-problem-1"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock.Describe Definition(string id, string name, string title, Formula statement, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static Formula Apply(Formula op, params Formula[] args) => new Formula.Apply(op, [.. args]);

    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] args) => Apply(Operator(name), args);

    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            Seq(Mathbb, Grp(F.Id("N"))), body);

    private static Formula LowerTerm()
    {
        Formula a = F.Id("a"), b = F.Id("b"), h = F.Id("h");
        var sum = Call("ceilDiv", Seq(a, Plus, b), h);
        return All("a", All("b", All("h", Seq(Call("lowerTerm", a, b, h), Eq, h, Sp, Open,
            D(2), Sp, sum, Minus, D(1), Plus, Call("ceilDiv", a, h), Plus, Call("ceilDiv", b, h), Close))));
    }

    private static Formula UpperTerm()
    {
        Formula a = F.Id("A"), b = F.Id("B");
        var gcdTerm = Seq(D(3), Open, a, Plus, b, Close, Minus, Apply(Gcd, a, b));
        var maxTerm = Seq(D(5), Sp, Apply(Max, a, b));
        return All("A", All("B", Seq(Call("upperTerm", a, b), Eq, Apply(Min, gcdTerm, maxTerm))));
    }

    private static Formula LowerMinimum()
    {
        Formula a = F.Id("a"), b = F.Id("b"), h = F.Id("h");
        var infimum = new Formula.Subscript(Operator("inf"), Seq(D(1), Le, Sp, h, Lt, a, Plus, b));
        return All("a", All("b", Seq(Call("lowerMin", a, b), Eq, infimum, Sp, Call("lowerTerm", a, b, h))));
    }

    private static Formula UpperMinimum()
    {
        Formula a = F.Id("a"), b = F.Id("b"), largeA = F.Id("A"), largeB = F.Id("B");
        var infimum = new Formula.Subscript(Operator("inf"), Seq(a, Le, Sp, largeA, Comma, Sp, b, Le, Sp, largeB));
        return All("a", All("b", Seq(Call("upperMin", a, b), Eq, infimum, Sp, Call("upperTerm", largeA, largeB))));
    }

    private static Formula Result()
    {
        Formula a = F.Id("a"), b = F.Id("b");
        return All("a", All("b", Seq(D(0), Lt, a, Sp, Rightarrow, Sp, D(0), Lt, b, Sp, Rightarrow, Sp,
            Call("lowerMin", a, b), Eq, Call("upperMin", a, b))));
    }
}
